"""Check literal operands through a second upstream process reading the emitted dependencies."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for arg in ['prepared','candidate','previous','upstream','work']:p.add_argument('--'+arg,required=True,type=Path)
a=p.parse_args(); a.work.mkdir(); h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ff=b'lib\xff.so'; utf8=b'lib\xef\xbf\xbd.so'; fe=b'lib\xfe.so'
cases={'remove-ff':[b'--remove-needed',ff],
       'identity-remove-add':[b'--remove-needed',ff,b'--add-needed',ff],
       'remove-ff-add-fe':[b'--remove-needed',ff,b'--add-needed',fe],
       'replace-remove-add':[b'--remove-needed',utf8,b'--replace-needed',ff,b'libold.so',b'--add-needed',fe]}
v={}
for arch in ['arm','s390x','native']:
 source=a.prepared/(arch+'-prepared.so'); pinned=h(source)
 for case,flags in cases.items():
  key=arch+'/'+case;v[key]={}
  for role in ['candidate','previous','upstream']:
   out=a.work/(arch+'-'+case+'-'+role);out.write_bytes(b'sentinel')
   cmd=[getattr(a,role),'--print-needed',*flags,'--output',out,source]
   r=subprocess.run(cmd,capture_output=True); assert h(source)==pinned
   q=subprocess.run([a.upstream,'--print-needed',out],capture_output=True) if not r.returncode else None
   assert q is None and out.read_bytes()==b'sentinel' or q is not None and q.returncode==0
   v[key][role]={'status':r.returncode,'stderr':r.stderr.hex(),'printed':r.stdout.hex(),'reopened':q.stdout.hex() if q else None,'input':pinned,'output':h(out),'flags':[x.hex() for x in flags]}
  print(key,[(r,v[key][r]['status'],v[key][r]['reopened']==v[key]['upstream']['reopened'],v[key][r]['printed']==v[key]['upstream']['printed']) for r in ['previous','candidate']],flush=True)
(a.work/'results.json').write_text(json.dumps(v,indent=2))
