"""Exercise the eight original cache decisions and both real output states independently."""
import argparse, concurrent.futures, hashlib, json, os, subprocess, tempfile
from pathlib import Path
selected='136e67532dbf7016501184dea50d4aa0ea57733e:research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326/selected-cf186/'
p=argparse.ArgumentParser(description=__doc__)
for n in ['repo','fixtures','out']:p.add_argument('--'+n,required=True,type=Path)
p.add_argument('--sdk',type=Path);p.add_argument('--lib',type=Path);p.add_argument('--native',type=Path);p.add_argument('--sha256')
a=p.parse_args();git=lambda n:subprocess.check_output(['git','-C',a.repo,'show',selected+n]);expected=json.loads(git('commands.json'))
sha=lambda b:hashlib.sha256(b).hexdigest()
def main(t):
    os.umask(0o022)
    memo=None
    if a.native:
        exe=a.native.resolve()
        if exe.suffix=='.zst':
            memo=os.memfd_create('candidate-patchelf')
            subprocess.run(['zstd','-dc',exe],stdout=memo,check=True);os.fchmod(memo,0o700);exe=Path('/proc/self/fd/'+str(memo))
        assert sha(exe.read_bytes())==a.sha256
    else:
        driver=t/'Predict.lean';driver.write_bytes(git('Predict.lean'))
        env=dict(os.environ,LEAN_PATH=str(a.lib.resolve()),PATH=str(a.sdk.resolve())+':'+os.environ['PATH'])
    def run(row):
        n,v=row;d=t/n;d.mkdir(parents=True);src=d/'INPUT';b=(a.fixtures/n).read_bytes();assert sha(b)==v['input'];src.write_bytes(b)
        if not a.native:
            dest=d/'prediction';r=subprocess.run([a.sdk/'lean','--run',driver,src,dest],cwd=d,env=env,text=True,capture_output=True,check=True)
            data=dict(input=sha(b),qualification=r.stdout.strip(),expected=sha(dest.read_bytes())if dest.exists()else None)
            assert data=={k:v[k]for k in data},n
        else:
            data=[]
            for prev in v['runs']:
                out=d/'OUT';out.unlink(missing_ok=True)
                if prev['existing']:out.write_bytes(b'sentinel');out.chmod(0o640)
                r=subprocess.run([exe,'--remove-needed','libfoo.so','--output','OUT','INPUT'],cwd=d,capture_output=True,pass_fds=(memo,) if memo is not None else ())
                observed=dict(existing=prev['existing'],code=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),mode=oct(out.stat().st_mode&0o7777) if out.exists()else None,sha256=sha(out.read_bytes())if out.exists()else None)
                assert observed==prev,(n,observed,prev)
                data.append(observed)
        assert src.read_bytes()==b
        return n,data
    with concurrent.futures.ThreadPoolExecutor(max_workers=2)as pool:r=dict(pool.map(run,expected.items()))
    a.out.write_text(json.dumps(r,indent=2)+'\n')
    print('PASS',len(r),'sources;',('16 literal native calls'if a.native else'8 source decisions and exact successful predicted bytes'))
with tempfile.TemporaryDirectory(prefix='mips-four-')as scratch:main(Path(scratch))
