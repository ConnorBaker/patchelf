"""Measure tracked Lean sources and the native entry's local compiler imports."""
import argparse,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('repo',nargs='+',type=Path);a=p.parse_args();out={}
for repo in a.repo:
 def git(*args):return subprocess.check_output(['git','-C',repo,*args],text=True)
 source=git('rev-parse','HEAD').strip()
 assert git('diff','--name-only','HEAD','--','lean')==''
 tracked=sorted(set(git('ls-tree','--name-only','-r','HEAD','lean').splitlines()))
 tracked=[f for f in tracked if f.endswith('.lean')]
 setup=json.loads((repo/'lean/.lake/build/ir/Patchelf/Main.setup.json').read_text())
 names={setup['name'],*setup['importArts']}
 local=sorted('lean/'+n.replace('.','/')+'.lean' for n in names if n.startswith('Patchelf.'))
 def count(files):
  lines=[line for f in files for line in (repo/f).read_bytes().splitlines()]
  return {'files':len(files),'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines)}
 assert set(local)<=set(tracked)
 out[source]={'trackedLean':count(tracked),'normalMainProjectSources':count(local),'externalImportArts':sorted(n for n in names if not n.startswith('Patchelf.'))}
print(json.dumps(out,indent=2))
