"""Compare the public compound path edit with cache removal followed by the normal CLI."""
import argparse,hashlib,json,os,shutil,struct,subprocess,tempfile
from pathlib import Path
a=argparse.ArgumentParser(description=__doc__)
for k in ('cli','oracle','input','removed','incompatible','app','loader','libc-dir','path'):a.add_argument('--'+k,type=Path,required=True)
a.add_argument('--fixed',action='store_true')
a.add_argument('--raw-root',type=Path,help='dedicated short absolute directory shared by paired runs')
a=a.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
def phdrs(b):
    phoff=struct.unpack_from('<Q',b,32)[0];w,n=struct.unpack_from('<HH',b,54)
    return [struct.unpack_from('<IIQQQQQQ',b,phoff+i*w) for i in range(n)]
def vendor(b):
    ph=phdrs(b);found=[]
    for p in (p for p in ph if p[0]==4):
        bases=[l[2]+p[3]-l[3] for l in ph if l[0]==1 and l[3]<=p[3] and p[3]+p[6]<=l[3]+l[5]]
        assert len(bases)==1
        pos=bases[0];end=pos+p[6];align=max(4,p[7])
        while pos+12<=end:
            n,d,typ=struct.unpack_from('<III',b,pos);ds=pos+((12+n+align-1)//align)*align
            if pos+12+n>end or ds+d>end:break
            if typ==0x67123456:found.append((b[pos+12:pos+12+n].hex(),b[ds:ds+d].hex()))
            pos=min(end,pos+(((ds+d-pos+align-1)//align)*align))
    return found
def dyn(tool,key,path):return subprocess.check_output([tool,key,path]).rstrip(b'\n')
def op(tool,args,src,dst):
    dst.write_bytes(b'SENTINEL')
    r=subprocess.run([tool,*args,'--output',dst,src],capture_output=True)
    saved=dst.read_bytes(); assert r.returncode==0 or saved==b'SENTINEL',(args,r.stderr)
    return r.returncode,saved,r.stderr.decode('ascii','backslashreplace').strip()
src=a.input.read_bytes();pure=a.removed.read_bytes()
original=vendor(src);assert original==vendor(pure)==[('','41424344')]
path=os.fsencode(a.path)
old= b'libalias.so';new=b'libmark.so'
expected_before=dyn(a.oracle,'--print-needed',a.input).splitlines()
assert expected_before==[old,new]
report={}
with tempfile.TemporaryDirectory() as name:
    wd=Path(name);shutil.copy2(a.app,wd/'app')
    rawroot=a.raw_root.resolve() if a.raw_root else wd
    rawroot.mkdir(exist_ok=True);rawdir=os.fsencode(rawroot)+b'/provider-\xff'
    if os.path.lexists(rawdir):assert os.readlink(rawdir)==path
    else:os.symlink(path,rawdir)
    trailer=b'PKG-TRAILER\x00\xff\xe6\xb5\x8b\x00END'
    tail_src=wd/'source-with-trailer';tail_src.write_bytes(src+trailer)
    tail_removed=wd/'removed-with-trailer';tail_removed.write_bytes(pure+trailer)
    def native(target):
        (wd/'librequest.so').write_bytes(target)
        r=subprocess.run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,wd/'app'],capture_output=True,env={'LC_ALL':'C','LD_DEBUG':'libs'})
        return r.returncode,r.stdout.decode('ascii','backslashreplace').splitlines(),[s.split(b'trying cached file=',1)[1].hex() for s in r.stderr.splitlines() if b'trying cached file=' in s]
    for label in ('flag','legacy','compound','raw-argv','raw-response','file-trailer'):
        desired=path if label not in ('raw-argv','raw-response') else rawdir
        response=wd/'raw-response';response.write_bytes(desired)
        operand=b'@'+os.fsencode(response) if label=='raw-response' else desired
        args=([b'set-rpath',operand] if label=='legacy' else [b'--set-rpath',operand])
        if label=='compound': args+=[b'--replace-needed',old,new]
        target=wd/'result'
        rr,seq,diag=op(a.cli,[b'--set-rpath',operand],tail_removed if label=='file-trailer' else a.removed,wd/'sequence')
        if label=='compound' and rr==0:rr,seq,diag=op(a.cli,[b'--replace-needed',old,new],wd/'sequence',wd/'sequence2')
        assert rr==0 and vendor(seq)==original,(label,rr,diag,vendor(seq))
        rc,b,reason=op(a.cli,args,tail_src if label=='file-trailer' else a.input,target)
        row={'status':rc,'diagnostic':reason,'request_hex':desired.hex(),'sequential':sha(seq)};report[label]=row
        if rc==0:
            row.update(actual=sha(b),same_as_sequential=(b==seq),vendor=vendor(b),runpath=dyn(a.oracle,'--print-rpath',target).hex(),needed=[s.hex() for s in dyn(a.oracle,'--print-needed',target).splitlines()])
            run=native(b);row['execution']=run
            assert row['runpath']==desired.hex() and row['vendor']==original and not run[2] and run[0]==0
            expected='91' if label=='compound' else '88'
            assert run[1]==[expected,desired.decode('ascii','backslashreplace')+'/'+('libmark.so' if label=='compound' else 'libalias.so')]
            assert dyn(a.oracle,'--print-needed',target).splitlines()==([new,new] if label=='compound' else expected_before)
        if label=='file-trailer' and rc==0:
            assert b.endswith(trailer) and b.count(trailer)==1
            row['tail_hex']=trailer.hex()
        if a.fixed:
            assert rc==0 and b==seq,(label,row,sha(b),sha(seq))
            rr,reissued,diag=op(a.cli,args,target,wd/'reissued')
            assert rr==0 and reissued==b,(label,rr,diag,sha(reissued))
            row['second_request_identical']=True
    srcpath=dyn(a.oracle,'--print-rpath',a.input)
    rc,b,_=op(a.cli,[b'--set-rpath',srcpath],a.input,wd/'identity')
    assert rc==0 and b==src
    for tool,label,inputfile in [(a.cli,'incompatible',a.incompatible),(a.oracle,'upstream-compound',a.input)]:
        opts=[b'--set-rpath',path]
        if label.endswith('compound'):opts+=[b'--replace-needed',old,new]
        rc,b,diag=op(tool,opts,inputfile,wd/'control')
        report[label]={'status':rc,'diagnostic':diag}
        if label=='incompatible':assert rc!=0 and b==b'SENTINEL'
        elif rc==0:
            report[label].update(output=sha(b),vendor=vendor(b),needed=dyn(tool,'--print-needed',wd/'control').decode().splitlines(),execution=native(b))
    assert src==a.input.read_bytes() and pure==a.removed.read_bytes()
print(json.dumps({'cli':sha(a.cli.read_bytes()),'oracle':sha(a.oracle.read_bytes()),'source':sha(src),'after_primitive':sha(pure),'same_request_file_identity':True,'cases':report},indent=2))
