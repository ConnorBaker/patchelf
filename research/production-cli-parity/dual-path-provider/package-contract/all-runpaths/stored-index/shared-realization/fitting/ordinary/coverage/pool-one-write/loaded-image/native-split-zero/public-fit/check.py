"""Exercise the frozen source qualifier and compare the ordinary native publication."""
import argparse, hashlib, json, os, subprocess, tarfile, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for opt in ('sdk','product','upper','output'):parser.add_argument('--'+opt,type=Path,required=True)
    a=parser.parse_args();prod=a.product.resolve();upper=a.upper.resolve();sdk=a.sdk.resolve()
    cli=prod/'.lake/packages/Cli/.lake/build/lib/lean';lib=prod/'.lake/build/lib/lean'
    env=os.environ | {'LEAN_PATH':':'.join(map(str,[upper,cli,lib])),'PATH':str(sdk)+':'+os.environ['PATH']}
    expected=json.loads((HERE.parent/'matched.json').read_text());profile=['linked','spare','split','file-prefix']
    def run(args):
        r=subprocess.run(args,cwd=temp,env=env,capture_output=True,text=True)
        return dict(status=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip())
    binary=prod/'.lake/build/bin/patchelf'; records={}
    with tempfile.TemporaryDirectory(prefix='force-bss-cases-') as t:
        temp=Path(t)
        with tarfile.open(HERE.parent/'fixture-inputs.tar.gz') as ar:
            for case in profile:
                n=case+'.so'; (temp/n).write_bytes(ar.extractfile(n).read())
        for case in profile:
            src=case+'.so';dest=temp/'out';target=b'pre-existing destination';before=sha(temp/src)
            for mode in ['native','public']:
                dest.write_bytes(target)
                args=([binary,'--force-rpath','--set-rpath','$ORIGIN/lib','--output','out',src] if mode=='native' else
                      [sdk/'lean','--run',upper/'VerifyCommand.lean',src,'$ORIGIN/lib','out'])
                r=run(args);r['output_sha']=sha(dest);r['sentinel']=dest.read_bytes()==target
                records.setdefault(case,{'source':before})[mode]=r
                print(case,mode,r['status'],r['stderr'],flush=True)
            stage=temp/'stage';stage.unlink(missing_ok=True)
            r=run([sdk/'lean','--run',HERE/'Source.lean',src,'$ORIGIN/lib','stage'])
            assert r['status']==0,r
            r['stage_sha']=sha(stage) if stage.exists() else None
            records[case]['subguards']=r
            assert before==sha(temp/src)==expected['cases'][case]['sha']
            got=records[case]
            assert got['public']['status']==1 and got['public']['sentinel']
            if case=='file-prefix':
                assert got['native']['status']==1 and got['native']['sentinel']
            else:
                assert got['native']['status']==0
                assert got['native']['output_sha']==r['stage_sha']==expected['cases'][case+'-upstream']['sha']
                assert got['public']['stderr']=='uncaught exception: expected one duplicate'
    a.output.write_text(json.dumps({'nativeSHA':sha(binary),'cases':records},indent=2)+'\n')
if __name__=='__main__':main()
