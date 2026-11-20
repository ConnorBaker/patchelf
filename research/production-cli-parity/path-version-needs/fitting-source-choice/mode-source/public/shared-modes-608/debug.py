#!/usr/bin/env python3
from pathlib import Path
import argparse,os,json,subprocess,hashlib
p=argparse.ArgumentParser();p.add_argument('--native',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);a=p.parse_args();H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert H(a.native)=='0ee901070dc593fc4643fd123315b88bb20fd49199c515b0d7c405102bbf6c1b';rows=[]
for mode in ['forced','ordinary']:
 root=a.stage/('provider-'+mode);src=root/'source.so';before=H(src)
 for how in ['flag','environment']:
  out=root/('debug-'+how+'.so');env=dict(os.environ);env.pop('LD_LIBRARY_PATH',None);env.pop('PATCHELF_DEBUG',None)
  if how=='environment':env['PATCHELF_DEBUG']='1'
  args=(['--debug']if how=='flag'else[])+(['--force-rpath']if mode=='forced'else[])+['--set-rpath','$ORIGIN/alternate','--output',str(out),str(src)]
  r=subprocess.run([a.native,*args],env=env,text=True,capture_output=True);assert r.returncode==0 and out.read_bytes()==(root/'proof.so').read_bytes()and H(src)==before
  rows.append({'mode':mode,'debug':how,'sourceSha':before,'outputSha':H(out),'stderr':r.stderr})
print(json.dumps(rows,indent=2))
