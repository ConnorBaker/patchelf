"""Distinguish invalid raw path bytes from a literal Unicode replacement by loading two actual providers."""
import argparse, hashlib, json, os, shutil, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('binary','source','lean','witness','provider','out'):
    p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--cpp',type=Path,required=True)
a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(exist_ok=False)
data=bytearray(a.source.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
assert sha(data)=='c50dec1436b83858fdeb8522652a4c075c9480864b77238bf7b0aa83b8ec9aaa'
# The old opaque reader's 24-byte span includes the dormant DT_NULL value. Drop that extra observer's extent.
struct.pack_into('<QQ',data,64+6*56+32,0,0)
names={'ff':b'v\xff','replacement':b'v\xef\xbf\xbd'}
for i,name in zip((1667,1674),names.values()):
    off=2016+i;assert not any(data[off:off+len(name)+1]);data[off:off+len(name)]=name
src=a.out/'input.elf';src.write_bytes(data);src.chmod(0o755)
pname=os.fsencode(a.provider.name)
for code,name in names.items():
    dest=os.fsencode(a.out)+b'/'+name
    os.mkdir(dest);open(dest+b'/'+pname,'wb').write(a.provider.read_bytes()+b'path-source-control-'+code.encode())
def run(args,**kw):return subprocess.run(args,cwd=a.out,capture_output=True,timeout=45,**kw)
result={}
for label,name in names.items():
    arg=a.out/(label+'.operand');arg.write_bytes(name)
    proof=run([a.lean,a.witness],env=dict(os.environ,PATCHELF_QUALIFIER_INPUT=str(src),PATCHELF_QUALIFIER_OPERAND=str(arg)))
    assert proof.returncode==0,(proof.stdout,proof.stderr)
    cdst=a.out/(label+'-upstream')
    cmd=run([os.fsencode(a.cpp),b'--set-rpath',name,b'--output',os.fsencode(cdst),os.fsencode(src)])
    assert cmd.returncode!=0 and not cdst.exists()
    result[label+'-upstream']={'commandStatus':cmd.returncode,'stderr':cmd.stderr.decode().strip(),'destination':cdst.exists()}
    for style,operand in [('literal',name),('response',b'@'+os.fsencode(arg))]:
        target=a.out/(label+'-'+style)
        cli=run([os.fsencode(a.binary),b'--set-rpath',operand,b'--output',os.fsencode(target),os.fsencode(src)])
        assert cli.returncode==0,(cli.stdout,cli.stderr)
        version=run([target,'--version'])
        traced=run([target],env=dict(os.environ,LD_TRACE_LOADED_OBJECTS='1'))
        lines=[l for l in traced.stdout.splitlines() if l.strip().startswith(pname+b' =>')]
        assert version.returncode==traced.returncode==0 and len(lines)==1
        loaded=lines[0].split(b'=> ',1)[1].split(b' (',1)[0]
        assert loaded==name+b'/'+pname,(label,style,loaded)
        result[label+'-'+style]={'operandHex':name.hex(),'file':sha(target.read_bytes()),
          'checkedOriginal':sha(data),'sourceWitness':proof.stdout.decode().strip(),
          'commandStatus':cli.returncode,'kernelStatus':version.returncode,'kernelVersion':version.stdout.decode().strip(),
          'actualLoaderFileHex':loaded.hex(),'provider':sha(open(os.fsencode(a.out)+b'/'+loaded,'rb').read())}
assert result['ff-literal']['file']==result['ff-response']['file']
assert result['replacement-literal']['file']==result['replacement-response']['file']
assert result['ff-literal']['provider']!=result['replacement-literal']['provider']
for label,name in [('not-stored',b'missing-spelling'),('nul-counted',b'v\xff\x00ignored')]:
    arg=a.out/(label+'.operand');arg.write_bytes(name)
    proof=run([a.lean,a.witness],env=dict(os.environ,PATCHELF_QUALIFIER_INPUT=str(src),PATCHELF_QUALIFIER_OPERAND=str(arg)))
    assert proof.returncode!=0
    target=a.out/(label+'-response');target.write_bytes(b'untouched')
    cmd=run([os.fsencode(a.binary),b'--set-rpath',b'@'+os.fsencode(arg),b'--output',os.fsencode(target),os.fsencode(src)])
    comparison={'operandHex':name.hex(),'sourceQualifier':proof.returncode,'commandStatus':cmd.returncode,
                'stderr':cmd.stderr.decode(errors='replace').strip(),'destination':sha(target.read_bytes())}
    if not cmd.returncode:
        target.chmod(0o755)
        guest=run([target,'--version']);comparison['kernelStatus']=guest.returncode
        trace=run([target],env=dict(os.environ,LD_TRACE_LOADED_OBJECTS='1'))
        rows=[l for l in trace.stdout.splitlines() if l.strip().startswith(pname+b' =>')]
        if rows:comparison['actualLoaderFileHex']=rows[0].split(b'=> ',1)[1].split(b' (',1)[0].hex()
    else:assert target.read_bytes()==b'untouched'
    result[label]=comparison
assert src.read_bytes()==data
(a.out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
