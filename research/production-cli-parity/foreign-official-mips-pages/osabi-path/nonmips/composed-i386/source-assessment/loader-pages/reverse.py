"""Rebuild the comparator above an exact VM source/facet prefix; use an empty work directory."""
import sys,gzip,json,hashlib,os,subprocess,shutil
from pathlib import Path
t,b,sdk=map(lambda v:Path(v).resolve(),sys.argv[1:4])
packet=Path(__file__).resolve().parent; sdk=sdk/'bin'
assert not t.exists() or not any(t.iterdir())
t.mkdir(exist_ok=True); tree=t/'src/Patchelf/Elf';tree.mkdir(parents=True)
shutil.copy(b/'Patchelf/Elf/ClassPlacement.lean',tree/'ClassPlacement.lean')
subprocess.run(['patch',tree/'ClassPlacement.lean',packet/'comparison.patch'],check=True)
ledger=json.load(gzip.open(packet.parent.parent/'on-d9e9/selected.json.gz')); h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); env=dict(os.environ,LEAN_PATH=f'{t}/lib:{b}',PATH=str(sdk)+':'+os.environ['PATH'])
def cone(m):
 seen={m}
 for i in ledger[m]['direct']:seen.update(cone(i))
 return seen
reach=cone('Patchelf.Main'); lower='Patchelf.Elf.ClassPlacement'; changes={m for m in reach if lower in cone(m)}; ordered=[]; audited={}
for m in reach:
 st=m.replace('.','/'); src=b/(st+'.lean'); obj=b/(st+'.olean')
 assert h(src)==ledger[m]['source'] and h(obj)==ledger[m]['artifact'],m
 for ext,sha in ledger[m]['facets'].items():assert h(b/(st+ext))==sha
for m in reach-changes:
 st=m.replace('.','/')
 for ext in ['.olean',*ledger[m]['facets']]:
  dest=t/'lib'/(st+ext);dest.parent.mkdir(parents=True,exist_ok=True)
  if not dest.exists():dest.symlink_to(b/(st+ext))
def build(m):
 if m in ordered or m not in changes:return
 for i in ledger[m]['direct']:build(i)
 st=m.replace('.','/'); src=t/'src'/(st+'.lean'); pr=b/(st+'.lean'); target=t/'lib'/(st+'.olean')
 if not src.exists():src.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(pr,src)
 target.parent.mkdir(parents=True,exist_ok=True)
 if not target.exists():subprocess.run([sdk/'lean','-o',target,st+'.lean'],cwd=t/'src',env=env,check=True)
 deps={}
 for o in subprocess.check_output([sdk/'lean','--deps',st+'.lean'],cwd=t/'src',env=env,text=True).splitlines():
  p=Path(o)
  for a in [t/'lib',b]:
   if p.is_relative_to(a):
    n='.'.join(p.relative_to(a).with_suffix('').parts)
    assert h(p)==(audited[n]['artifact'] if n in ordered else ledger[n]['artifact'])
    deps[n]=h(p);break
 assert set(deps)==set(ledger[m]['direct']),m
 audited[m]=dict(source=h(src),artifact=h(target),direct=deps);ordered.append(m);print(m,flush=True)
build('Patchelf.Main')
t.joinpath('rebound.json').write_text(json.dumps(audited,sort_keys=True,indent=2))

assert audited == json.load(gzip.open(packet/"rebound.json.gz"))
