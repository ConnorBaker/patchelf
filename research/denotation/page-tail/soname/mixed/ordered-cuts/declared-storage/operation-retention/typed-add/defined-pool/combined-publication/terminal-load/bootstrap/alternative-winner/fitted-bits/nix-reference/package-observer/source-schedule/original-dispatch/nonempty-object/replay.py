"""Rebuild the nonempty-object source law and replay the enrolled two-path package."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,subprocess as sp,tempfile
HERE=Path(__file__).resolve().parent
ORDER=('ObjectFrames','ObjectOriginal','ObjectAcquisition')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def run(sdk,tiers,source,work):
    record=json.load(gzip.open(HERE/'bindings.json.gz'))
    assert sha(sdk/'lean')==record['lean'] and sha(source)==record['input']
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[work,*tiers]))}
    for rel, digest in record['lower'].items():
        path=next(t/rel for t in tiers if (t/rel).is_file())
        assert sha(path)==digest,rel
    for n in ORDER:
        f=work/(n+'.lean');f.write_bytes((HERE/f.name).read_bytes());assert sha(f)==record['upper'][n]['source']
        sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',f.name],cwd=work,env=env,check=True)
        assert sha(work/(n+'.olean'))==record['upper'][n]['olean'],n
    sp.run([sdk/'leanchecker','--fresh','ObjectAcquisition'],cwd=work,env=env,check=True)
    assert sha(HERE/'ObjectCase.lean')==record['upper']['ObjectCase']['source']
    result=sp.check_output([sdk/'lean','-DwarningAsError=true',HERE/'ObjectCase.lean'],cwd=work,
                           env=env|{'PATCHELF_OBJECT_SOURCE':str(source)},text=True)
    assert result==(HERE/'observed.txt').read_text()
    print(result,end='')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--sdk',type=Path,required=True)
    parser.add_argument('--tier',type=Path,required=True,action='append');parser.add_argument('--input',type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-object-sources-') as tmp:
        run(args.sdk.resolve(),[p.resolve() for p in args.tier],args.input.resolve(),Path(tmp))
