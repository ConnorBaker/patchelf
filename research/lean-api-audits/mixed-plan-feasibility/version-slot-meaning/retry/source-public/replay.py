"""Rebind changed sources on the verified 87a public tier and check actual eff95 publication."""
from pathlib import Path
import argparse,gzip,hashlib,io,json,os,shutil,subprocess,tarfile,tempfile
from graphlib import TopologicalSorter
HERE=Path(__file__).resolve().parent
SOURCE='eff95d1057fa99266baa5d9a98d58b524102d174'
ARCHIVE='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
def main():
    ap=argparse.ArgumentParser()
    for key in ['repo','sdk_bin','lower']:ap.add_argument(key,type=Path)
    ap.add_argument('--research-ref',default='audit/lean-rebased-upstream')
    a=ap.parse_args()
    repo,sdk,lower=a.repo.resolve(),a.sdk_bin.resolve(),a.lower.resolve()
    get=lambda ref,path:subprocess.check_output(['git','-C',repo,'show',f'{ref}:{path}'])
    digest=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
    old=json.load(gzip.open(HERE/'parent.json.gz'));new=json.load(gzip.open(HERE/'selected.json.gz'))
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp); w=d/'work'; w.mkdir()
        env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(w))
        def run(cmd,**opts):return subprocess.run(cmd,cwd=w,env=env,check=True,**opts)
        for n,r in old.items():
            base=Path(*n.split('.'));(w/base.parent).mkdir(parents=True,exist_ok=True)
            for suf in ['.lean','.olean','.olean.private','.olean.server','.ir']:
                fi=lower/base.with_suffix(suf)
                if fi.is_file():shutil.copyfile(fi,w/base.with_suffix(suf))
            for suf,k in [('.lean','source'),('.olean','artifact')]:assert digest(w/base.with_suffix(suf))==r[k],n
        (d/'version').write_bytes(get(SOURCE,'version'))
        file='Patchelf/Elf/MixedPathSpelling.lean'; (w/file).write_bytes(get(SOURCE,'lean/'+file))
        run(['patch','--silent','-p1','-i',str(HERE/'upper.patch')])
        changed={n for n,r in new.items() if n not in old or r['source']!=old[n]['source']}
        count=0
        for n in TopologicalSorter({n:r['deps'] for n,r in new.items()}).static_order():
            r=new[n];base=Path(*n.split('.'));fi=base.with_suffix('.lean')
            assert digest(w/fi)==r['source'],n
            if n in changed or any(a in changed for a in r['deps']):
                changed.add(n)
                run(['lean','-DwarningAsError=true','-o',base.with_suffix('.olean'),fi],stdout=subprocess.PIPE)
                count+=1
            assert all(digest(w/base.with_suffix(s))==h for s,h in r['facets'].items()),n
            deps=run(['lean','--deps',fi],text=True,stdout=subprocess.PIPE).stdout.splitlines()
            actual={'.'.join(Path(p).resolve().relative_to(w).with_suffix('').parts) for p in deps if Path(p).resolve().is_relative_to(w)}
            assert actual==r['deps'].keys(),n
        run(['leanchecker','OriginalCommand'])
        with tarfile.open(fileobj=io.BytesIO(get(a.research_ref,ARCHIVE))) as z:one=z.extractfile('one').read()
        seed=one.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0')
        for n,r in json.loads((HERE/'fixtures.json').read_text()).items():
            data=bytearray(seed)
            for i,b in r['changes'].items():data[int(i)]=b
            out=d/n;out.write_bytes(data);assert digest(out)==r['sha256'],n
        for name,expected in [('PlanCases','plan'),('PublicCases','public')]:
            fi=name+'.lean';shutil.copyfile(HERE/fi,w/fi)
            out=run(['lean','-DwarningAsError=true',fi],stdout=subprocess.PIPE).stdout
            assert out==(HERE/(expected+'.log')).read_bytes(),name
        assert digest(d/'proved-versym-actual')==digest(d/'expected')
        print(f'{len(new)} bound modules, {count} newly compiled, kernel and all source/public controls pass')
if __name__=='__main__':main()
