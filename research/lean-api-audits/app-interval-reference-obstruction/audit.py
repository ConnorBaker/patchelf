from pathlib import Path
import os,json,gzip,hashlib,subprocess
D=Path(__file__).parent;P=Path('/tmp/patchelf-cache-watch-growth-q2xSvnE6/packet');S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64');roots=[D,Path('/tmp/patchelf-cache-watch-growth-q2xSvnE6/current'),Path('/tmp/patchelf-equal-mode-joint-Bpln1s4k/whole')];env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,roots));A=json.loads(gzip.decompress((P/'bindings.json.gz').read_bytes()))['modules'];H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for n in ['AppIntervalContents','RefuseRetained','ExactAppCase']:
 f=D/(n+'.lean');direct={};sdk={}
 for line in subprocess.check_output([S/'bin/lean','--deps',f],env=env,text=True).splitlines():
  q=Path(line)
  if q.is_relative_to(S):sdk[str(q.relative_to(S))]=H(q);continue
  for root in roots:
   if q.is_relative_to(root):name='.'.join(q.relative_to(root).with_suffix('').parts);break
  else:raise ValueError(q)
  direct[name]=H(q)
 b=f.read_bytes();A[n]={'kind':'research','sourceSha':H(f),'objectSha':H(D/(n+'.olean')),'physical':len(b.splitlines()),'nonblank':sum(bool(x.strip()) for x in b.splitlines()),'direct':direct,'sdk':sdk}
selected=set()
def visit(n):
 if n in selected:return
 selected.add(n)
 r=A[n];rel=Path(*n.split('.')).with_suffix('.olean');f=next((root/rel for root in roots if (root/rel).exists()),None);assert f and H(f)==r['objectSha'],n
 for dep,sha in r['direct'].items():assert sha==A[dep]['objectSha'],(n,dep);visit(dep)
 for path,sha in r['sdk'].items():assert H(S/path)==sha,(n,path)
visit('RefuseRetained');caller=set(selected);visit('ExactAppCase');cost={}
for label,ns in [('caller',caller),('withExactCorollary',selected)]:cost[label]={k:[len(xs),sum(A[n]['physical'] for n in xs),sum(A[n]['nonblank'] for n in xs)] for k in ['all','research','production','Cli'] for xs in [[n for n in ns if k=='all' or A[n]['kind']==k]]}
(D/'bindings.json.gz').write_bytes(gzip.compress(json.dumps({n:A[n] for n in selected},sort_keys=True,separators=(',',':')).encode(),mtime=0));(D/'cost.json').write_text(json.dumps(cost,indent=2));print(json.dumps(cost,indent=2))
