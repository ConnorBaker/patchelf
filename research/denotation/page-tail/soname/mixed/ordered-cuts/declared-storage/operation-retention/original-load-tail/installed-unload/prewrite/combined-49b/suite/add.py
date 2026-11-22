from paired import *
from concurrent.futures import ThreadPoolExecutor
import importlib.util
spec=importlib.util.spec_from_file_location('readers',study/'scan.py');readers=importlib.util.module_from_spec(spec);spec.loader.exec_module(readers)
request='$ORIGIN/libaudit917.so';records=load(study/'commands.json.gz');earlier=load(study/'commands-106c.json.gz')
assert len(records)==42 and len(earlier)==42
env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
sha=suite.digest
def main():
 p=d/'add';p.mkdir();(p/'libaudit917.so').write_bytes(gzip.decompress((g/'operation-retention/contexts-c623/long-directory-name.gz').read_bytes()));(p/'libaudit917.so').chmod(0o555)
 def run(arg):
  i,row=arg;src=Path(row['path']);assert sha(src)==row['sha'];out={'path':str(src),'source':row['sha'],'editors':{}}
  for tag,editor in [('selected',selected),('candidate',ed)]:
   dst=p/f'{i}-{tag}';dst.write_bytes(b'unchanged-file');mtime=dst.stat().st_mtime_ns;t=time.monotonic();ps=sp.run([editor,'--add-needed',request,'--output',dst,src],capture_output=True,env=env);b=dst.read_bytes();v=dict(exit=ps.returncode,stdout=ps.stdout.decode(),stderr=ps.stderr.decode(),sha=h(b),seconds=round(time.monotonic()-t,4));out['editors'][tag]=v
   if ps.returncode:v['unchanged']=b==b'unchanged-file' and dst.stat().st_mtime_ns==mtime
   else:
    geo=readers.geom(b);v['observed']=geo;v['requested']=all(len(row['source'][k])==len(geo[k]) and all(y[0]==[[1,request]]+x[0] for x,y in zip(row['source'][k],geo[k])) for k in ['section','mapped'])
   assert sha(src)==row['sha']
  out['prior']=dict(d111=row['editors']['old']['sha'],upstream=row['editors']['up']['sha'],vm106c=earlier[i]['sha'])
  return out
 with ThreadPoolExecutor(2) as exc:ret=list(exc.map(run,enumerate(records)))
 put('add.json.gz',ret)
if __name__=='__main__':main()

