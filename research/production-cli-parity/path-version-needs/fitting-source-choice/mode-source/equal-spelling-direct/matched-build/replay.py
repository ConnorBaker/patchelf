"""Replay one recorded theorem and its compiler-selected dependencies from a supplied matching product."""
import argparse,gzip,hashlib,json,os,subprocess,tarfile
from pathlib import Path
from functools import cache
parser=argparse.ArgumentParser(description=__doc__)
for n in ('sdk','product','product-imports','out'):parser.add_argument('--'+n,type=Path,required=True)
parser.add_argument('--cli-source',type=Path,help='compiler-pinned Cli source if the product worktree has no Lake packages')
parser.add_argument('--world',choices=['before','after'],default='after')
parser.add_argument('root',nargs='+')
a=parser.parse_args()
packet=Path(__file__).resolve().parent
w=a.out.resolve();w.mkdir(exist_ok=False,parents=True)
src=w/'source';lib=w/'lib';src.mkdir();lib.mkdir()
with tarfile.open(packet/'research-sources.tar.gz','r:gz') as tx:tx.extractall(src,filter='data')
ledger=json.load(gzip.open(packet/(a.world+'-bindings.json.gz')))
selected=set()
def visit(n):
 if n in selected:return
 selected.add(n)
 for x in ledger[n]['direct']:visit(x)
for n in a.root:visit(n)
@cache
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
env={**os.environ,'LEAN_PATH':str(lib)}
def facets(f):
 return {s:sha(f.with_suffix(s)) for s in ['.olean','.olean.private','.olean.server','.ir'] if f.with_suffix(s).exists()}
done=set()
while selected-done:
 batch=sorted(n for n in selected-done if set(ledger[n]['direct'])<=done)
 assert batch
 for n in batch:
  row=ledger[n];rel=Path(*n.split('.'));out=(lib/rel).with_suffix('.olean');out.parent.mkdir(exist_ok=True,parents=True)
  if row['category']=='research':
   f=(src/rel).with_suffix('.lean')
   assert sha(f)==row['sourceSha'],n
   subprocess.run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','--root='+str(src),'-o',out,f],env=env,check=True)
  else:
   p=a.product if row['category']=='product' else (a.cli_source or a.product/'.lake/packages/Cli')
   f=(p/rel).with_suffix('.lean')
   assert sha(f)==row['sourceSha'],n
   raw=(a.product_imports/rel).with_suffix('.olean')
   if not raw.is_file() and row['category']=='Cli':raw=(p/'.lake/build/lib/lean'/rel).with_suffix('.olean')
   if n in ('Patchelf.Main','Patchelf.CLI.Flags') and (not raw.is_file() or facets(raw)!=row['facets']):
    subprocess.run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','--root='+str(p),'-o',out,f],env=env,check=True)
   else:
    for s,h in row['facets'].items():
     r=raw.with_suffix(s);assert sha(r)==h,(n,s)
     out.with_suffix(s).symlink_to(r.resolve())
  assert facets(out)==row['facets'],(n,'output')
  deps={};sdk={}
  for line in subprocess.check_output([a.sdk/'bin/lean','--deps',f],env=env,text=True).splitlines():
   d=Path(line)
   if d.is_relative_to(a.sdk):sdk[str(d.relative_to(a.sdk))]=sha(d)
   else:deps['.'.join(d.relative_to(lib).with_suffix('').parts)]=facets(d)
  assert deps==row['direct'] and sdk==row['sdk'],(n,'import setup')
  done.add(n);print(n,flush=True)
print(f'{len(done)} modules verified')
