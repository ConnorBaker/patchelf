from pathlib import Path
import hashlib,os,subprocess as sp,json,struct
def measure(d,lib,case,driver,sdk,watch):
    env={'LEAN_PATH':str(lib),'PATH':os.defpath,'LC_ALL':'C'}
    result={}
    original=(case/'entry672').read_bytes();assert struct.unpack_from('<Q',original,24)[0]==672
    evidence={}; wanted=(case/'entry672.offered').read_bytes();assert [i for i,(a,b) in enumerate(zip(original,wanted)) if a!=b]==[65256]
    for label,entry,operand,va in [('default',672,'x',None),('entry-one',1,'x',None),('changed',672,'x',130792),('equal',672,'x',130793),('unrealizable',672,'will-not-fit',None)]:
        file=d/'request-input';b=bytearray(original);struct.pack_into('<Q',b,24,entry);file.write_bytes(b)
        out=d/'request-output';out.write_bytes(b'sentinel');out.chmod(0o640);old=out.stat()
        cmd=[sdk/'lean','--run',*( [watch,str(va)] if va is not None else [driver] ),'--add-rpath',operand,'--output',out,file]
        c=sp.run(cmd,capture_output=True,env=env,timeout=40)
        data=out.read_bytes();res={'rc':c.returncode,'error':c.stderr.decode().strip(),'sha':hashlib.sha256(data).hexdigest()}
        if c.returncode: assert data==b'sentinel' and old.st_mtime_ns==out.stat().st_mtime_ns and old.st_mode==out.stat().st_mode
        else:
            w=bytearray(wanted);struct.pack_into('<Q',w,24,entry);assert w==data
        result[label]=res
    return result

if __name__=='__main__':
    import argparse,tarfile,tempfile
    h=Path(__file__).resolve().parent
    q=h.parent.parent
    ap=argparse.ArgumentParser()
    ap.add_argument('prefix',type=lambda p:Path(p).resolve())
    ap.add_argument('sdk',type=lambda p:Path(p).resolve())
    a=ap.parse_args()
    repo=next(x.parent for x in h.parents if x.name=='research')
    kit,=(repo/'research').rglob('normal-native-8d616f014/three-fixtures.tar.gz')
    with tempfile.TemporaryDirectory(prefix='elf-role-') as t,tarfile.open(kit) as ar:
        d=Path(t)
        for n,z in [('source','entry672'),('out54','entry672.offered')]:
            b=bytearray(ar.extractfile(n).read());struct.pack_into('<Q',b,24,672);(d/z).write_bytes(b)
        result=measure(d,a.prefix,d,q.parent/'Run.lean',a.sdk,q/'tail-realization/Watched.lean')
        assert result==json.loads((h/'results.json').read_text())
        run=sp.run([a.sdk/'lean','-DwarningAsError=true','--run',h/'Rights.lean',d/'entry672',d/'entry672.offered'],
                   env={'LEAN_PATH':str(a.prefix),'PATH':os.defpath,'LC_ALL':'C'},text=True,capture_output=True,check=True)
        assert run.stdout==(h/'checked.log').read_text()
        print('Two changed-entry default requests, both explicit watches, unavailable spelling and independently re-elected roles match.')
