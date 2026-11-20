"""Rebuild every research source and apply the original-only qualifier."""
import argparse,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for k in ('sdk','production','imports','work'):ap.add_argument('--'+k,type=Path,required=True)
ap.add_argument('--original-cli',type=Path);ap.add_argument('--original-lib',type=Path)
ap.add_argument('--split-pairs',type=Path)
a=ap.parse_args();work=a.work.resolve();work.mkdir(parents=True,exist_ok=False);src=work/'source';lib=work/'imports';lib.mkdir()
here=Path(__file__).resolve().parent;shutil.copytree(here/'source',src);pins=json.loads((here/'sources.json').read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for n,r in pins.items():
 f=Path(n.replace('.','/')+'.lean');root=src if r['owner']=='research' else a.production.resolve()
 assert sha(root/f)==r['sha256'],n
for f in a.imports.resolve().rglob('*'):
 if f.is_dir():continue
 rel=f.relative_to(a.imports.resolve());n=str(rel).split('.')[0].replace('/','.')
 if pins.get(n,{}).get('owner')=='research':continue
 target=lib/rel;target.parent.mkdir(exist_ok=True,parents=True);target.symlink_to(f)
sdk=a.sdk.resolve();env=dict(os.environ,LEAN_PATH=str(lib));built=set()
def run(args):return subprocess.run(args,cwd=src,env=env,check=True,capture_output=True,text=True)
def build(n):
 if n in built or pins.get(n,{}).get('owner')!='research':return
 f=Path(n.replace('.','/')+'.lean')
 for dep in re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)',(src/f).read_text(),re.M):build(dep)
 target=(lib/f).with_suffix('.olean');target.parent.mkdir(exist_ok=True,parents=True)
 proc=run([sdk/'bin/lean','-j1','-DwarningAsError=true','-o',target,f]);assert 'sorryAx' not in proc.stdout
 print(n,proc.stdout.strip(),flush=True);built.add(n)
for n in pins:build(n)
observations=here/'observations';inputs=json.loads((here.parent/'e24/observations/inputs.json').read_text())
for k,f in [('cli',a.original_cli),('lib',a.original_lib)]:
 if f is None:continue
 assert sha(f)==inputs[k]['sha']
 for module,label in [('StoredFiles','stored'),('FreshFiles','fresh')]:
  proc=run([sdk/'bin/lean','--run',module+'.lean',f.resolve(),inputs[k]['requests']['last-dir']['suffix']])
  assert proc.stdout==(observations/(k+'-'+label+'.log')).read_text();print(proc.stdout,end='',flush=True)
if a.split_pairs:
 files=[line.split()[1] for line in a.split_pairs.read_text().splitlines()]
 assert len(files)==12
 proc=run([sdk/'bin/lean','--run','Matrix.lean',*files])
 assert proc.stdout==(observations/'matrix.log').read_text();print(proc.stdout,end='',flush=True)
