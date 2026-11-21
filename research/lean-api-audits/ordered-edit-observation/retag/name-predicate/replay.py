"""Kernel replay on the same 912 normal source/facet tier used for the ordinal retag."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--lower',required=True,type=Path);ap.add_argument('--sdk',required=True,type=Path)
a=ap.parse_args();git=lambda *cmd:subprocess.check_output(['git',*cmd],cwd=a.repo)
old='1601a8dcc';manifest=next(n for n in git('ls-tree','-r','--name-only',old).decode().splitlines() if n.endswith('shared-dispatch/on-912/main.gz'))
ledger=json.loads(gzip.decompress(git('show',old+':'+manifest)))
roots={'Patchelf.Elf.ClassPathSlot','Patchelf.Elf.ElfFile','Patchelf.Elf.Splice'}
for _ in ledger:roots|={k for n in roots for k in ledger[n]['direct']}
for n in roots:
    r=ledger[n];f=a.lower.resolve()/n.replace('.','/')
    for e,h in {'.lean':r['source'],**r['facets']}.items():assert hashlib.sha256(f.with_suffix(e).read_bytes()).hexdigest()==h
with tempfile.TemporaryDirectory(prefix='retag-name-')as d:
    w=Path(d);env=dict(os.environ,PATH=str(a.sdk.resolve())+':'+os.environ['PATH'],LEAN_PATH=d+':'+str(a.lower.resolve()))
    (w/'StringReads.lean').write_bytes(git('show','758306120:research/production-cli-parity/verdef-cleanup/StringReads.lean'))
    for n in ['StringReads','NamePredicate','TagName','Cases']:
        subprocess.run(['lean','-DwarningAsError=true','-o',w/(n+'.olean'),n+'.lean'],cwd=w if n=='StringReads'else p,env=env,check=True)
        subprocess.run(['leanchecker',n],cwd=w,env=env,check=True)
print(f'{len(roots)} lower modules verified; four kernels and eight executable checks passed.')
