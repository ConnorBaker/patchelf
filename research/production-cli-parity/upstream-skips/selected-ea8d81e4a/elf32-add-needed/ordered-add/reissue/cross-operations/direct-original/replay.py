#!/usr/bin/env python3
"""Bounded, self-cleaning source-reverse replay; needs the authenticated c5 normal bootstrap."""
from pathlib import Path
import argparse, tempfile, tarfile, gzip, json, hashlib, os, shutil, subprocess as sp, time
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--base',type=Path,required=True);ap.add_argument('--sdk',type=Path,required=True);ap.add_argument('--report',type=Path);a=ap.parse_args();a.base=a.base.resolve();a.sdk=a.sdk.resolve()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
base=json.load(gzip.open(P/'base.gz','rt'));main=json.load(gzip.open(P/'main.gz','rt'));union=json.load(gzip.open(P/'union.gz','rt'))
start=time.monotonic();result={'baseModules':len(base),'sourceModules':len(union),'steps':[]}
def linked(src,dst):
 try:os.link(src.resolve(),dst)
 except OSError as e:
  if e.errno!=18:raise
  shutil.copyfile(src,dst)
with tempfile.TemporaryDirectory(prefix='direct-remove-replay-',dir=a.base.parent) as tmp:
 W=Path(tmp)
 for n,x in base.items():
  f=Path(n.replace('.','/'))
  for ext,h in {'.lean':x['source'],**x['facets']}.items():
   src=(a.base/f).with_suffix(ext);assert src.is_file() and sha(src)==h,(n,ext,'bootstrap mismatch')
   dst=(W/'baseline'/f).with_suffix(ext);dst.parent.mkdir(parents=True,exist_ok=True);linked(src,dst)
 for name in ['sources.tar.gz','inputs.tar.gz']:
  with tarfile.open(P/name)as t:
   assert all(not Path(x.name).is_absolute() and '..'not in Path(x.name).parts and x.isfile() for x in t.getmembers())
   t.extractall(W,filter='data')
 for n,x in base.items():
  f=Path(n.replace('.','/'))
  for ext in x['facets']:
   dst=(W/'lower'/f).with_suffix(ext);linked((W/'baseline'/f).with_suffix(ext),dst)
 for name in ['version','base.gz','run.py','edge.py','audit.py']:shutil.copyfile(P/name,W/name)
 for n,x in union.items():
  f=W/('lower'if n in main else'proof')/Path(n.replace('.','/')+'.lean');assert sha(f)==x['source'],(n,'source mismatch')
 for n,x in json.load(open(P/'inputs.json')).items():assert sha(W/n)==x['sha256'],n
 env=dict(os.environ,LEAN_PATH=f'{W}/proof:{W}/lower',PATH=str(a.sdk)+':'+os.environ['PATH'],DIRECT_SDK=str(a.sdk))
 def run(cmd,cwd,log):
  tick=time.monotonic();z=sp.run(list(map(str,cmd)),cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT);(W/log).write_bytes(z.stdout);result['steps'].append({'log':log,'rc':z.returncode,'seconds':time.monotonic()-tick});assert z.returncode==0,(log,z.stdout.decode(errors='replace')[-3000:])
 changed=['Patchelf.Elf.OrderedAdd','Patchelf.Elf.DirectRemoval','Patchelf.CLI.Flags','Patchelf.Main']
 for n in changed:
  f=Path(n.replace('.','/')+'.lean')
  for ext in ['.olean','.olean.private','.olean.server','.ir']:(W/'lower'/f).with_suffix(ext).unlink(missing_ok=True)
  run([a.sdk/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],W/'lower',n+'.log')
 order=[];seen=set()
 def visit(n):
  if n in seen or n in main:return
  seen.add(n)
  for k in union[n]['direct']:visit(k)
  order.append(n)
 visit('DirectPublication')
 for n in order:
  f=W/'proof'/(n+'.lean')
  if n in ['DirectSource','DirectPublication']:
   run([a.sdk/'lean','-DwarningAsError=true','-o','proof/'+n+'.olean','proof/'+n+'.lean'],W,n+'.log')
  else:run([a.sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],W/'proof',n+'.log')
 run([a.sdk/'leanchecker','DirectPublication'],W,'kernel.log')
 run(['python3',W/'run.py'],W,'commands.log');run(['python3',W/'edge.py'],W,'edges.log')
 originals=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','equal','different','short','blocked','duplicate-source','marked-cache']
 run([a.sdk/'lean','--run','proof/AllCases.lean',*originals],W,'all-cases.log')
 run([a.sdk/'lean','--run','proof/PublicCases.lean',*originals[:8]],W,'public-cases.log')
 for name in ['commands.json','edges.json']:
  assert json.load(open(W/name))==json.load(open(P/name)),name
 for name in ['all-cases.log','public-cases.log']:assert (W/name).read_bytes()==(P/name).read_bytes(),name
 run(['python3',W/'audit.py'],W,'audit.log')
 fresh=json.load(gzip.open(W/'union.gz','rt'));assert set(fresh)==set(union)
 result['replayed']=len(order);result['artifactDifferences']={n:[k for k,h in x['facets'].items()if fresh[n]['facets'].get(k)!=h]for n,x in union.items()if x['facets']!=fresh[n]['facets']}
 result['edges']=sum(len(x['direct'])for x in fresh.values());result['seconds']=time.monotonic()-start
 result['scratchRemovedOnExit']=True
if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
