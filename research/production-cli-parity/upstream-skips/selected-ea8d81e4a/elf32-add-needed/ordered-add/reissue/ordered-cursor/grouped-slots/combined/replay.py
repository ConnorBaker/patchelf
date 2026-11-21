#!/usr/bin/env python3
"""Checked two-leaf normal reverse and direct REMOVE public proof on b14's exact lower."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tarfile,tempfile
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--lower',required=True,type=Path);ap.add_argument('--sdk',required=True,type=Path);ap.add_argument('--repo',required=True,type=Path);args=ap.parse_args()
P=Path(__file__).resolve().parent
R=P.parents[2]/'cross-operations/direct-original'
assert R.exists()
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
sha=lambda b:hashlib.sha256(b).hexdigest()
base=load(R/'main.gz');final=load(P/'combo-public.gz')
pin='ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94'
git=lambda p:subprocess.check_output(['git','show',pin+':'+p],cwd=args.repo)
sdk=args.sdk.resolve()
with tempfile.TemporaryDirectory(prefix='dependency-adapter-replay-') as tmp:
 t=Path(tmp);w=t/'lean';w.mkdir();(t/'version').write_bytes(git('version'));env={**os.environ,'LEAN_PATH':str(w),'PATH':str(sdk)+':'+os.environ['PATH']}
 def run(cmd,**kw):return subprocess.run(cmd,cwd=w,env=env,check=True,**kw)
 for n,r in base.items():
  stem=Path(n.replace('.','/')); changed=n in ['Patchelf.Main','Patchelf.CLI.Flags']
  for e,h in {'.lean':r['source'],**r['facets']}.items():
   inp=(args.lower/stem).with_suffix(e);dst=(w/stem).with_suffix(e);dst.parent.mkdir(exist_ok=True,parents=True);assert sha(inp.read_bytes())==h,(n,e)
   if changed:
    if e=='.lean':dst.write_bytes(git('lean/'+str(stem)+'.lean'))
   else:
    try:os.link(inp.resolve(),dst)
    except OSError:shutil.copyfile(inp,dst)
 def build(n):
  stem=n.replace('.','/')
  run([sdk/'lean','-DwarningAsError=true','-o',stem+'.olean',stem+'.lean'])
 build('Patchelf.CLI.Flags');build('Patchelf.Main')
 seen=set(base)
 with tarfile.open(R/'sources.tar.gz') as ar:
  def visit(n):
   if n in seen:return
   for k in final[n]['direct']:visit(k)
   src=ar.extractfile('proof/'+n+'.lean').read()
   if n=='DirectSource':src=src.replace(b'unfold directDependencyRewrite\n',b'unfold directDependencyRewrite keepDependencyPayloads\n')
   (w/(n+'.lean')).write_bytes(src);build(n);seen.add(n)
  visit('DirectPublication')
 for n,r in final.items():
  f=w/n.replace('.','/')
  assert sha(f.with_suffix('.lean').read_bytes())==r['source'],n
  for ext,h in r['facets'].items():
   assert sha(f.with_suffix(ext).read_bytes())==h,(n,ext)
 run([sdk/'leanchecker','DirectPublication'])
 # Independent numeric row plans consume only the original two real binaries.
 controls=t/'held'
 run(['python3',P.parents[1]/'grouped-interactions/recover.py',args.repo.resolve(),controls])
 shutil.copyfile(P.parents[1]/'grouped-interactions/replay.py',controls/'matrix.py')
 for spec in [P.parent/'run.py',P/'source.py']:shutil.copyfile(spec,controls/spec.name)
 run(['python3',controls/'run.py',sdk/'lean',w])
 run(['python3',controls/'source.py'])
 for name in ['results.json','predicted.json']:assert json.loads((controls/name).read_bytes())==json.loads((P/name).read_bytes())
 print('Verified 172 source and facet rows, direct publication kernel, 16 actual writes and source predictions.')
