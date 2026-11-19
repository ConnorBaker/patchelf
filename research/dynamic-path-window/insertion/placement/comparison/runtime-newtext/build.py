"""Build the frozen primary source closure; optionally reuse an established consistent parent."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys
p=argparse.ArgumentParser();p.add_argument('--lake',required=True,type=Path);p.add_argument('--mathlib',required=True,type=Path);p.add_argument('--out',type=Path,default=Path(__file__).parent/'build');p.add_argument('--parent-result',type=Path);p.add_argument('--parent-olean',type=Path);a=p.parse_args()
base=Path(__file__).resolve().parent;manifest=json.load(open(base/'primary/manifest.json'));modules=manifest['modules'];out=a.out.resolve();out.mkdir(exist_ok=False);(out/'imports').mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert bool(a.parent_result)==bool(a.parent_olean),'supply both parent arguments'
parent={}
if a.parent_result:
 evidence=json.load(open(a.parent_result))
 # Both accepted schemas carry the same source/artifact SHA256 record fields.
 keys=[k for k in ('sources','modules') if k in evidence]
 assert len(keys)==1,'parent result must contain exactly one sources or modules catalogue'
 parent=evidence[keys[0]]
 assert isinstance(parent,dict),'parent catalogue must be an object'
 for n,m in parent.items():
  assert isinstance(m,dict) and all(isinstance(m.get(k),str) and len(m[k])==64 for k in ('source_sha256','artifact_sha256')),f'invalid parent hash record: {n}'
order=[]
def visit(n):
 if n in order:return
 for d in modules[n]['dependencies']:visit(d)
 order.append(n)
for n in manifest['roots']:visit(n)
same={};records={}
for n in order:
 m=modules[n];src=base/'primary'/m['file'];assert sha(src)==m['sha256'],n
 same[n]=n in parent and parent[n]['source_sha256']==m['sha256']and all(same[d]for d in m['dependencies'])
 if same[n]:
  old=a.parent_olean/(n+'.olean');assert sha(old)==parent[n]['artifact_sha256'],n
  shutil.copyfile(old,out/'imports'/(n+'.olean'));records[n]={'status':'reused-whole-source-transitive-identity','source_sha256':sha(src),'artifact_sha256':sha(old),'parent_result':str(a.parent_result.resolve())}
 else:
  cmd=[sys.executable,str(base/'compile-leaf.py'),str(out),n,str(src),str(a.lake.resolve()),str(a.mathlib.resolve())]
  r=subprocess.run(cmd);assert r.returncode==0,n
  records[n]={'status':'fresh-compiled-and-all-owned-audited','source_sha256':sha(src),'artifact_sha256':sha(out/'imports'/(n+'.olean'))}
(out/'result.json').write_text(json.dumps({'status':'pass','parent_precondition':'If supplied, the parent must already have established source-consistent transitive compilation evidence. This script checks whole selected source ancestry before reuse.','modules':records},indent=2)+'\n');print(out/'result.json')
