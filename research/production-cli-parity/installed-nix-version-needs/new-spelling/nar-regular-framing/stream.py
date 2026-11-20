#!/usr/bin/env python3
from pathlib import Path
import argparse,hashlib,json,subprocess
H=b'0123456789abcdfghijklmnpqrsvwxyz'; assert len(H)==32
p=argparse.ArgumentParser();p.add_argument('--frame',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=False);rows=[]
for name,data,wanted in [('empty',b'',False),('short',H[:-1],False),('exact',H,True),('head',H+b'!',True),('tail',b'!'+H,True),('middle',b'!'+H+b'!',True),('invalid',H[:16]+b'e'+H[17:],False),('elf',b'\x7fELF'+H+b'\0',True),('length48',H[:-1]+b'!'*17,False)]:
 f=out/name;f.write_bytes(data)
 for executable in [False,True]:
  f.chmod(0o755 if executable else 0o644)
  for stride in [1,2,7,31,32,33,65536]:
   nar=out/'control.nar';r=subprocess.run([str(a.frame.resolve()),str(f),str(nar),str(stride),H.decode()+'-candidate'],capture_output=True,text=True,check=True)
   found={l.split()[0] for l in r.stdout.splitlines()};assert ('raw'in found)==('nar'in found)==wanted
   rows.append({'case':name,'source_sha256':hashlib.sha256(data).hexdigest(),'exec':executable,'stride':stride,'found':wanted})
(out/'control.nar').unlink();(out/'stream.json').write_text(json.dumps(rows,indent=2)+'\n');print('PASS126 actual NAR/raw fragment+mode controls')
