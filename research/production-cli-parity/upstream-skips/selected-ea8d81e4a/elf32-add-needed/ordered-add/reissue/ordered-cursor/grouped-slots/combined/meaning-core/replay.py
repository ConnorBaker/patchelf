"""Rebuild the product reverse and compatibility comparisons with the exact cee upper."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tarfile,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser()
ap.add_argument('--lower',type=Path,required=True,help='flat cee 172 direct-public baseline; five later sources from the sibling archive')
ap.add_argument('--sdk',type=Path,required=True,help='Lean 4.29.1 bin directory')
ap.add_argument('--repo',type=Path,required=True)
a=ap.parse_args(); old=load(P.parent/'balanced-source/bindings.json.gz');final=load(P/'bindings.gz')
with tempfile.TemporaryDirectory(prefix='dep-meaning-replay-') as temp:
 t=Path(temp);w=t/'candidate';w.mkdir()
 env={**os.environ,'LEAN_PATH':str(w),'PATH':str(a.sdk.resolve())+':'+os.environ['PATH']}
 run=lambda opts,**kw:subprocess.run(opts,cwd=w,env=env,check=True,**kw)
 def git(path):return subprocess.check_output(['git','show','bd922c2ae61b16ce153348f257b0bc4ebfb245f3:'+path],cwd=a.repo)
 (t/'version').write_bytes(git('version'));seen=set()
 affected={"Patchelf.CLI.Flags"}
 while (new:={n for n,r in old.items() if set(r["direct"])&affected}-affected):affected|=new
 for n,r in old.items():
  k=Path(n.replace('.','/'));same=n not in affected
  for ext,h in {'.lean':r['source'],**r['facets']}.items():
   orig=(a.lower/k).with_suffix(ext); dest=(w/k).with_suffix(ext)
   if n in ["SlotSource","SwapRows","Cardinal","SlotEffect","SlotPublic"]:
    if ext != ".lean":continue
    orig=P.parent/"balanced-source"/(n+".lean")
   assert sha(orig)==h,(n,ext)
   dest.parent.mkdir(parents=True,exist_ok=True)
   if same:
    try:os.link(orig.resolve(),dest)
    except OSError:shutil.copyfile(orig,dest)
   elif ext=='.lean':dest.write_bytes(git('lean/Patchelf/CLI/Flags.lean')if n=='Patchelf.CLI.Flags'else orig.read_bytes())
  if same:seen.add(n)
 run(['patch','-p0','-i',P/'adapters.patch'])
 for n in ['Compare','ExactSchedule']:shutil.copyfile(P/(n+'.lean'),w/(n+'.lean'))
 def visit(n):
  if n in seen:return
  for dep in final[n]['direct']:visit(dep)
  stem=n.replace('.','/')
  run(['lean','-DwarningAsError=true','-o',stem+'.olean',stem+'.lean'])
  seen.add(n)
 for n in final:visit(n)
 for n,r in final.items():
  k=w/n.replace('.','/')
  for ext,h in {'.lean':r['source'],**r['facets']}.items():assert sha(k.with_suffix(ext))==h,(n,ext)
  assert all(final[d]['facets']['.olean']==h for d,h in r['direct'].items())
 for n in ['Patchelf.Main','ExactSchedule','SlotPublic']:run(['leanchecker',n])
 arc=P.parents[3]/'cross-operations/direct-original/inputs.tar.gz'
 with tarfile.open(arc)as ar:
  for n in ['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','different','short','blocked','empty','invalid','marked-cache']:
   (t/n).write_bytes(ar.extractfile(n).read())
 cp=P.parent/'balanced-source/BalancedCases.lean';shutil.copyfile(cp,w/cp.name)
 run(['lean','--run',cp.name,*[str(t/n)for n in ['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','different','short','blocked','marked-cache']]])
 print('All source/facet bindings and three kernels passed.')
