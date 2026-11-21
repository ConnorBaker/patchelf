"""Use the existing 82e66c0a8 compiled graph as read-only input."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

args = argparse.ArgumentParser()
for k in ('repo','sdk','fixtures'):
    args.add_argument(k,type=Path)
args.add_argument('parents',type=Path,nargs='+')
a = args.parse_args()
repo,sdk,fixtures = (p.resolve() for p in (a.repo,a.sdk,a.fixtures))
here = Path(__file__).resolve().parent
base = 'research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent'
rev = '82e66c0a86346e5ce1481c227cfb10a8f4a0cab2'
def blob(path,source_revision=rev):
    return subprocess.check_output(['git','-C',repo,'show',source_revision+':'+path])
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
registry = json.loads(gzip.decompress(blob(base+'/traversal/graph.json.gz')))
bindings = json.loads(gzip.decompress((here/'reverse.json.gz').read_bytes()))
names = 'MipsRowScan TapeDefinitions OldFields Schedule RoomShape RowFields Rows Source Joined Literal Referent Exit RunProof'.split()
fixtures_sha = json.loads((here/'measurements.json').read_text())['fixtures']
with tempfile.TemporaryDirectory() as tmp:
    for kind in ('ordinary','wp'):
        work = Path(tmp)/kind
        work.mkdir()
        env = dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],
                   LEAN_PATH=':'.join([str(work),*(str(p.resolve()) for p in a.parents)]))
        def run(*cmd, **kw):
            return subprocess.run(cmd,env=env,cwd=work,check=True,**kw)
        for n in names:
            if n == 'MipsRowScan':
                path = 'research/production-cli-parity/mips-runtime-debug/source-compaction-rows/'+n+'.lean'
            elif n in 'TapeDefinitions OldFields Schedule RoomShape RowFields Rows Source'.split():
                path = base+'/traversal/'+n+'.lean'
            else:
                path = base+'/'+n+'.lean'
            src = work/(n+'.lean')
            src.write_bytes(blob(path, "cbab4a622aa8d755b0d153f3758b58b978462016" if n=="MipsRowScan" else rev))
            assert digest(src)==registry[n]['source'],n
        if kind=='wp':
            run('patch','-p0','-i',here/'loops.patch')
        for n in names:
            src = work/(n+'.lean')
            rec = bindings[kind][n]
            assert digest(src)==rec['source'],n
            deps = run('lean','--deps',src,capture_output=True,text=True).stdout.splitlines()
            inputs = {Path(d).name:digest(Path(d)) for d in deps if not Path(d).is_relative_to(sdk)}
            assert inputs==rec['imports'],(n,inputs)
            run('lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
            assert digest(work/(n+'.olean'))==rec['olean'],n
        for n in ('Exit','RunProof'):
            run('leanchecker',n)
        run('lean','-DwarningAsError=true',here/'Diagnostics.lean')
        for name,sha in fixtures_sha.items():
            assert digest(fixtures/name)==sha,name
            shutil.copy(fixtures/name,work/name)
        order='free.so neighbor.so full-relative.so owned-padding.so owned-size.so'.split()
        result=run('lean','--run','RunProof.lean',*order,capture_output=True,text=True)
        assert result.stdout==(here/'cases.log').read_text(),result.stdout
        hashes=''.join(digest(f)+'  '+f.name+'\n' for f in sorted(work.glob('*.cert')))
        assert hashes==(here/'hashes').read_text(),hashes
print('Both kernels and five controls agree for both traversal proofs.')
