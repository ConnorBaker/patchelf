"""Replay the prior public command populations against a rebuilt joined compiler tier."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys,subprocess,os,gzip,json,hashlib
repo,j,sdk=map(lambda a:Path(a).resolve(),sys.argv[1:4])
g=lambda r,p:subprocess.check_output(['git','-C',repo,'show',r+':'+p])
p=j/'public';c=j/'cache';q='research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326'
s='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c92c8d14'
def ck(k):
 r=subprocess.run([sys.executable,p/'previous/controls.py',repo,p,sdk,k],capture_output=True);(j/(k+'.focus.log')).write_bytes(r.stdout+r.stderr);r.check_returncode()
def cache():
 w=c/'joined';f=c/'controls';f.mkdir(exist_ok=True)
 fixtures=json.loads(gzip.decompress(g('200d089c4',q+'/fixtures.json.gz')))
 exp=json.loads(g('443aaa3c',s+'/cache/decisions.json'))
 h=lambda b:hashlib.sha256(b).hexdigest()
 fixtures={next(n for n,v in exp.items() if v['input']==r['sha256']):r for r in fixtures.values()}
 for n,r in fixtures.items():
  b=bytes.fromhex(r['bytes']);assert h(b)==r['sha256']==exp[n]['input'];(f/n).parent.mkdir(parents=True,exist_ok=True);(f/n).write_bytes(b)
 (f/'Predict.lean').write_bytes(g('01cff6353',q+'/selected-cf186/Predict.lean'))
 (f/'Observer.lean').write_bytes(g('200d089c4',q+'/source/OrdinaryControls.lean'))
 env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
 out={};rows=subprocess.check_output([sdk/'lean','--run',f/'Observer.lean',*fixtures],env=env,cwd=f).decode();(j/'cache.focus.log').write_text(rows)
 def prediction(n):
  dst=f/(n.replace('/','_')+'.out');b=subprocess.check_output([sdk/'lean','--run',f/'Predict.lean',n,dst],cwd=f,env=env).decode().strip();return n,dict(input=h((f/n).read_bytes()),qualification=b,expected=h(dst.read_bytes())if dst.exists()else None)
 with ThreadPoolExecutor(max_workers=4)as workers:out.update(workers.map(prediction,fixtures))
 assert out==exp;(j/'decisions.json').write_text(json.dumps(out,indent=2)+'\n')
with ThreadPoolExecutor(max_workers=4)as pool:
 jobs=[pool.submit(ck,k)for k in ['mips','bare','i386']]+[pool.submit(cache)]
 for f in jobs:f.result()
for k,old in [('PublicWidthCases','width-expected.log'),('CrossedCases','cross-expected.log')]:
 assert (p/'logs'/(k+'.log')).read_bytes()==(p/'previous'/old).read_bytes(),k
