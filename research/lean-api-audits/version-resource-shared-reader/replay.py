"""Replay against an explicitly supplied consistent, built original source donor."""
from pathlib import Path
import argparse, json, subprocess as sp, sys, tarfile, os
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--donor',type=Path,required=True,help='built original 055b7bcb lean directory, including native trace/object files')
p.add_argument('--lean',type=Path,required=True)
p.add_argument('--out',type=Path,required=True,help='new empty evidence directory')
a=p.parse_args(); here=Path(__file__).resolve().parent
R=a.repo.resolve(); B=a.donor.resolve(); D=a.out.resolve(); D.mkdir(exist_ok=False,parents=True)
run=lambda xs,**kw:sp.run([str(x)for x in xs],check=True,**kw)
roster=json.loads((here/'source-roster.json').read_text())
for m in roster:
 rel=m.replace('.','/')+'.lean'
 expected=sp.check_output(['git','show','055b7bcb:lean/'+rel],cwd=R)
 if (B/rel).read_bytes()!=expected:raise SystemExit('donor source mismatch: '+m)
archive=D/'source.tar'
with archive.open('wb')as f:run(['git','archive','055b7bcb','lean','version'],cwd=R,stdout=f)
C=D/'candidate'; C.mkdir()
with tarfile.open(archive)as t:t.extractall(C,filter='data')
run(['git','apply',here/'candidate.patch'],cwd=C)
run([sys.executable,here/'reverse.py','--candidate',C/'lean','--donor',B,'--out',D/'bound','--lean',a.lean])
# Same native helper compiled against the original public signature; link both implementations.
setup=json.loads((B/'.lake/build/ir/Patchelf/Elf/MappedPathSet.setup.json').read_text())
setup.update(package=None,name='Resources',isModule=True)
lib=B/'.lake/build/lib/lean'
setup['importArts']['Patchelf.Elf.MappedPathSet']=[str(lib/('Patchelf/Elf/MappedPathSet'+s))for s in ['.olean','.ir','.olean.server']]
(D/'Resources.setup.json').write_text(json.dumps(setup))
run([a.lean,'-DwarningAsError=true',here/'Resources.lean','-o',D/'Resources.olean','-c',D/'Resources.c','--setup',D/'Resources.setup.json'],cwd=C/'lean')
run([sys.executable,here/'native.py','--donor',B,'--out',D])
results=[]
for count in [1024,65535]:
 values=[]
 for mode in ['old','shared']:
  q=sp.run([str(D/mode),str(count)],capture_output=True,text=True,timeout=60)
  row=dict(mode=mode,count=count,code=q.returncode,stdout=q.stdout,stderr=q.stderr)
  results.append(row)
  (D/'native-results.json').write_text(json.dumps(results,indent=2))
  if q.returncode:raise SystemExit('native helper failed; see native-results.json')
  values.append(q.stdout)
 if values[0]!=values[1]:raise SystemExit('native helper observations differ')
# Compile the universal semantic equality using original setup plus exact fresh PVN bindings.
setup=json.loads((B/'.lake/build/ir/Patchelf/Elf/PathVersionNeeds.setup.json').read_text())
setup.update(package=None,name='MeaningEquality',isModule=False)
m='Patchelf.Elf.PathVersionNeeds'; stem=m.replace('.','/')
setup['importArts'][m]=[str(D/'bound'/(stem+s))for s in ['.olean','.ir','.olean.server']]
# This non-module proof imports private data for reduction of every lower dependency.
for arts in setup['importArts'].values():
 for art in list(arts):
  private=Path(art+'.private')
  if art.endswith('.olean') and private.exists(): arts.append(str(private))
(D/'MeaningEquality.setup.json').write_text(json.dumps(setup))
run([a.lean,'-DwarningAsError=true',here/'MeaningEquality.lean','-o',D/'MeaningEquality.olean','--setup',D/'MeaningEquality.setup.json'],cwd=C/'lean')
print('PASS: five actual callers; universal semantic projection; four scoped native controls')
