from paired import *
import runpy
from concurrent.futures import ThreadPoolExecutor
api=runpy.run_path(str(r/'research/production-cli-parity/add-rpath-composition/role-transfer/replay.py'));observe=api['observe'];component=api['components'];xs=load(prev/'installed.json.gz')['files']
arg='$ORIGIN/../lib';w=d/'installed';w.mkdir();env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
def one(pair):
 i,row=pair;src=Path(row['path']);assert suite.digest(src)==row['sha'];before=observe(src);text=component(before['named'],arg);rec={'path':str(src),'original':row['sha'],'roles':before,'component':arg,'actualSetArg':text}
 for label,exe in [('selected',selected),('upstream',kit.REFERENCE),('candidate',ed)]:
  rec[label]={}
  for verb,req in [('add',arg),('set',text)]:
   dst=w/f'{i}-{label}-{verb}';dst.write_bytes(b'sentinel');dst.chmod(0o640);t=dst.stat();start=time.monotonic()
   q=sp.run([exe,'--'+verb+'-rpath',req,'--output',dst,src],capture_output=True,env=env)
   ans={'rc':q.returncode,'stdout':q.stdout.hex(),'stderr':q.stderr.decode(),'sha':suite.digest(dst),'size':dst.stat().st_size,'seconds':round(time.monotonic()-start,4)}
   if q.returncode:ans['preserved']=dst.read_bytes()==b'sentinel' and dst.stat().st_mtime_ns==t.st_mtime_ns and dst.stat().st_mode==t.st_mode
   else:
    roles=observe(dst);ans['roles']=roles
    ans['retained']=all([v for v in roles[k] if v[0] in ('NEEDED','SONAME')]==[v for v in before[k] if v[0] in ('NEEDED','SONAME')] for k in ('linked','loaded'))
    ans['requested']=all(any(tag=='RUNPATH' and path==component(before[k],arg) for tag,path in roles[k]) for k in ('linked','loaded'))
   rec[label][verb]=ans;assert suite.digest(src)==row['sha']
   if verb=='set' or label=='upstream':dst.unlink()
 return rec
with ThreadPoolExecutor(2) as pool:z=list(pool.map(one,enumerate(xs)))
put('installed.json.gz',z)
