"""Reopen every saved ELF and evaluate the predecessor's standalone public API."""
from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess,tempfile
p=argparse.ArgumentParser()
for n in ('larger','sequence','standalone','reader','imports','lake','mathlib','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a=argparse.Namespace(**{k:v.resolve() for k,v in vars(a).items()});d=Path(tempfile.mkdtemp(prefix='sequence controls ',dir=a.out))
env={k:os.environ[k] for k in ('PATH','HOME','TMPDIR','LANG','LC_ALL') if k in os.environ}
env['LEAN_PATH']=str(a.imports.resolve())
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],env=env,cwd=a.mathlib,text=True).strip()
def run(mod,*args):return subprocess.run([a.lake.with_name('lean'),'--run',mod,*args],cwd=d,env=env,capture_output=True,text=True,timeout=240)
def get(mod,*args):
    r=run(mod,*args);assert r.returncode==0,(r.stdout,r.stderr);return r.stdout.strip()
def digest(b):return hashlib.sha256(b).hexdigest()
b=a.larger.read_bytes();assert digest(b)=='5d7becc8a81d4b16f7c150ff18b03133e917433ea737437c2fd108684293fba2'
row=0x390+3*24
assert struct.unpack_from('<IIq',b,row+8)==(1025,3,0)
result=[]
for case,typ,ordinal,ok in [('wide-none',256,0xfffffffe,True),('wide-glob-invalid',1025,0xfffffffe,False),('wide-glob-42',1025,42,True)]:
    orig=bytearray(b);struct.pack_into('<IIq',orig,row+8,typ,ordinal,-197)
    src=d/(case+'.src');src.write_bytes(orig)
    mid=d/(case+'.set');dst=d/(case+'.end')
    sentinel=b'keep the artifact';mid.write_bytes(sentinel);dst.write_bytes(sentinel)
    text='shared';r=run(a.sequence,src,text,mid,dst)
    record={'case':case,'type':typ,'ordinal':ordinal,'addend':-197,'original':digest(orig),'sequence_exit':r.returncode,'error':r.stderr.strip()}
    assert (r.returncode==0)==ok,(case,r.stderr)
    if ok:
        fresh=d/(case+'.reopened')
        get(a.standalone,'remove',mid,fresh)
        assert dst.read_bytes()==fresh.read_bytes()
        independent=d/(case+'.rehome')
        get(a.standalone,'rehome',src,text,independent)
        assert mid.read_bytes()==independent.read_bytes()
        for target in [mid,dst]:
            assert get(a.reader,src,target)=='wholeRoleGeometrySame=true;nameInputsSame=true'
            assert struct.unpack_from('<IIq',target.read_bytes(),row+8)==(typ,ordinal,-197)
        record.update(middle=digest(mid.read_bytes()),final=digest(dst.read_bytes()),separate_process_reopened=True)
    else:
        assert mid.read_bytes()==dst.read_bytes()==sentinel and 'consulted ordinal' in r.stderr
        record['sentinels_preserved']=True
    assert src.read_bytes()==orig
    result.append(record)
print(json.dumps(result,indent=2))
