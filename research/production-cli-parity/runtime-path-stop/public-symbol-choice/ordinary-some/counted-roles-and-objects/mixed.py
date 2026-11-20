"""Read the actual exported datum, the printed string and the ABI byte after each command."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('editor','objects','operand','data_reader','out'):p.add_argument(k,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=False)
get=lambda f: subprocess.check_output([a.data_reader,f]).decode().strip()
r=[]
for off in [38,39,40,42,46]:
 src=a.objects/f'data-at-{off}.so'; before=src.read_bytes()
 for mode in [[],['--force-rpath']]:
  for label,options in [('set',[]),('print',['--print-rpath']),('os',['--set-os-abi','linux']),('both',['--set-os-abi','linux','--print-rpath'])]:
   target=a.out/f'object-{off}-{label}-{bool(mode)}.so';target.write_bytes(b'SENTINEL')
   cmd=[a.editor,*options,*mode,'--set-rpath','@'+str(a.operand),'--output',target,src]
   q=subprocess.run(cmd,capture_output=True); data=target.read_bytes()
   assert src.read_bytes()==before
   if q.returncode:
    assert data==b'SENTINEL'
    val=path=abi=None
   else:
    val=get(target);path=subprocess.check_output([a.editor,'--print-rpath',target]).hex();abi=data[7]
   r.append(dict(offset=off,force=bool(mode),case=label,status=q.returncode,error=q.stderr.decode(),stdout=q.stdout.hex(),source=get(src),object=val,path=path,abi=abi,sourceSha=hashlib.sha256(before).hexdigest(),outputSha=hashlib.sha256(data).hexdigest()))
(a.out/'results.json').write_text(json.dumps(r,indent=2)+'\n')
print([(x['case'],x['status'],x['source'],x['object']) for x in r if x['offset']==39 and not x['force']])
