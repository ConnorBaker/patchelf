"""Recheck the selected 107-module closure after the three-module source reverse."""
import gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
repo,sdk,lib,out=map(Path,sys.argv[1:])
def git(rev,path):return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
def H(b):return hashlib.sha256(b).hexdigest()
base=json.loads(gzip.decompress(git('89f76865','research/production-cli-parity/foreign-official-mips-pages/osabi-path/candidate/bindings.json.gz')))
expected=json.loads(gzip.decompress(Path(__file__).with_name('bindings.json.gz').read_bytes()))
full={}; changed=['Patchelf.CLI.FlagArgs','Patchelf.CLI.Flags','Patchelf.Main']
for n,row in base.items():
    stem=lib/n.replace('.','/');src=stem.with_suffix('.lean').read_bytes(); hs=H(src)
    artifact=H(stem.with_suffix('.olean').read_bytes())
    if n in changed:
        assert hs==expected[n]['source']
        deps={}
        for l in subprocess.check_output([sdk/'bin/lean','--deps',stem.with_suffix('.lean')],env=dict(os.environ,LEAN_PATH=str(lib)),text=True,cwd=lib).splitlines():
            f=Path(l)
            if not f.is_relative_to(sdk):deps['.'.join(f.relative_to(lib).with_suffix('').parts)]=H(f.read_bytes())
        assert set(deps)==set(row['direct'])
    else:
        assert hs==row['source'] and artifact==row['artifact']
        deps=row['direct']
    full[n]=dict(source=hs,artifact=artifact,direct=deps,physical=len(src.splitlines()),nonblank=sum(bool(x.strip()) for x in src.splitlines()))
assert all(full[dep]['artifact']==sha for row in full.values() for dep,sha in row['direct'].items())
out.write_bytes(gzip.compress(json.dumps(full,sort_keys=True).encode(),mtime=0))
for g in [base,full]:print(len(g),sum(r['physical'] for r in g.values()),sum(r['nonblank'] for r in g.values()),sum(len(r['direct']) for r in g.values()))
