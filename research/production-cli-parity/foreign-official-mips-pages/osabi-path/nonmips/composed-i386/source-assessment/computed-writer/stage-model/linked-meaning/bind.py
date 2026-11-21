"""Bind a replay against the shared computed writer and exact approved product tier."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(a,d):
 lower=[a.writer,a.product]; env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,*lower])),PATH=str(a.sdk/'bin')+os.pathsep+os.environ['PATH']); graph={}; ordered=['RetainedPoolRead','AppendNames','LinkedReader','LinkedMeaning']
 for name in ordered:
  shutil.copy(here/(name+'.lean'),d/(name+'.lean'))
  subprocess.run([a.sdk/'bin/lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=d,env=env,check=True)
 def visit(m):
  if m in graph:return
  path=Path(*m.split('.')); folder=next(x for x in [d,*lower] if (x/path.with_suffix('.olean')).exists())
  src=folder/path.with_suffix('.lean');obj=folder/path.with_suffix('.olean'); deps={}
  for line in subprocess.check_output([a.sdk/'bin/lean','--deps',path.with_suffix('.lean')],cwd=folder,env=env,text=True).splitlines():
   z=Path(line)
   for root in [d,*lower]:
    if z.is_relative_to(root):
     key='.'.join(z.relative_to(root).with_suffix('').parts);visit(key);assert graph[key]['artifact']==digest(z);deps[key]=graph[key]['artifact'];break
  graph[m]=dict(source=digest(src),artifact=digest(obj),physical=len(src.read_text().splitlines()),nonblank=sum(bool(l.strip()) for l in src.read_text().splitlines()),direct=deps)
 visit('LinkedMeaning')
 for name in ordered:subprocess.run([a.sdk/'bin/leanchecker',name],cwd=d,env=env,check=True)
 enc=json.dumps(graph,sort_keys=True,separators=(',',':')).encode()
 if a.record:a.record.write_bytes(gzip.compress(enc,mtime=0))
 else:assert graph==json.load(gzip.open(here/'bindings.json.gz'))
 print(len(graph),sum(len(n['direct']) for n in graph.values()),sum(n['physical'] for n in graph.values()),sum(n['nonblank'] for n in graph.values()))
if __name__=='__main__':
 p=argparse.ArgumentParser()
 for key in ['sdk','writer','product','record']:p.add_argument('--'+key,type=lambda v:Path(v).resolve(),required=key!='record')
 a=p.parse_args()
 with tempfile.TemporaryDirectory() as x:run(a,Path(x))
