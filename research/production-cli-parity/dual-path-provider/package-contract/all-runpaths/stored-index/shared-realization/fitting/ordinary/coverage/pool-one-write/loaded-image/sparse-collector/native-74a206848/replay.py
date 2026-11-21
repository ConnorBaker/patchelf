"""Finite ordinary FORCE comparison; binaries are explicit immutable external inputs."""
import argparse, hashlib, json, os, stat, struct, subprocess as sp, tarfile, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(a):
    frozen=json.loads((HERE/'receipt.json').read_text())
    for label in ('native','selected','upstream'):
        assert sha(getattr(a,label))==frozen['binaries'][label],label
    archive=HERE.parent.parent/'native-split-zero/fixture-inputs.tar.gz'
    guest=archive.with_name('replay.py')
    assert sha(archive)==frozen['fixtureArchive']
    results=[]
    with tempfile.TemporaryDirectory(prefix='patchelf-block-replay-') as temp:
        work=Path(temp)
        with tarfile.open(archive,'r:gz') as tar:
            for name in ('linked','spare','split','file-prefix'):
                src=work/(name+'.so');src.write_bytes(tar.extractfile(name+'.so').read());original=sha(src)
                before=json.loads(sp.check_output(['python3',guest,'--guest',src],text=True))
                outputs={}
                for label in ('selected','native','upstream'):
                    for pre in (False,True):
                        dest=work/(name+'-'+label+('-sentinel' if pre else '-fresh')+'.so')
                        if pre:dest.write_bytes(b'destination sentinel');dest.chmod(0o640)
                        p=sp.run([getattr(a,label),'--force-rpath','--set-rpath','$ORIGIN/lib','--output',dest,src],capture_output=True,text=True,timeout=60)
                        expected=1 if label=='selected' and name=='file-prefix' else 0
                        assert p.returncode==expected,(name,label,p.stderr)
                        assert sha(src)==original
                        rec={'source':name,'editor':label,'sentinel':pre,'exit':p.returncode,'stderr':p.stderr}
                        if p.returncode:
                            assert dest.read_bytes()==b'destination sentinel' if pre else not dest.exists()
                            if pre:assert stat.S_IMODE(dest.stat().st_mode)==0o640
                        else:
                            current=json.loads(sp.check_output(['python3',guest,'--guest',dest],text=True))
                            assert current==before,(name,label,current,before)
                            outputs[label]=dest.read_bytes();rec['outputSHA']=sha(dest);rec['guest']=current
                        results.append(rec)
                assert outputs['native']==outputs['upstream'],name
        if a.libzstd:
            assert sha(a.libzstd)==frozen['versionSource']
            values=[]
            for label in ('selected','native'):
                dest=work/(label+'-version.so')
                sp.run([getattr(a,label),'--clear-symbol-version','memcpy','--output',dest,a.libzstd],check=True,capture_output=True)
                values.append(dest.read_bytes())
            assert values[0]==values[1] and values[0]!=a.libzstd.read_bytes()
        if a.sdk and a.product:
            candidate=work/'mixed.so';candidate.write_bytes(outputs['native'])
            # outputs above contains the final mixed image. Drop only its fourth backing byte.
            wire=bytearray(candidate.read_bytes());start=struct.unpack_from('<Q',wire,32)[0];step,count=struct.unpack_from('<HH',wire,54)
            slot,=[i for i in range(start,start+step*count,step) if struct.unpack_from('<II6Q',wire,i)==(1,6,0,0x120000,0x120000,4,1<<20,65536)]
            struct.pack_into('<Q',wire,slot+32,3);wrong=work/'wrong.so';wrong.write_bytes(wire)
            src=work/'file-prefix.so';env=os.environ.copy();lib=a.product/'lean/.lake/build/lib/lean';cli=a.product/'lean/.lake/packages/Cli/.lake/build/lib/lean'
            env['LEAN_PATH']=str(cli)+':'+str(lib)
            p=sp.run([a.sdk/'lean','--run',HERE/'Probe.lean',src,candidate,wrong],env=env,capture_output=True,text=True,check=True,timeout=120)
            assert 'retained=Except.ok () direct=Except.ok () check=true' in p.stdout
            assert 'retained=Except.error "initial object data changed"' in p.stdout and 'check=false' in p.stdout
    return results
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('native','selected','upstream'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('libzstd','sdk','product','report'):p.add_argument('--'+name,type=Path)
    a=p.parse_args();result=run(a)
    if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n')
    print('PASS 24 normal CLI outcomes, complete native arrays and exact upstream candidate bytes')
