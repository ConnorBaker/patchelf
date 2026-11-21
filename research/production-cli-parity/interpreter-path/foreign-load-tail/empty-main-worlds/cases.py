"""Derive the empty and near-empty Linux-main geometry controls from the pinned upstream file."""
import argparse,subprocess,struct,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['fixture','lean','library','probe','output']: p.add_argument(n,type=Path)
p.add_argument('--editor',type=Path)
a=p.parse_args()
import os
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp);base=a.fixture.read_bytes();paths=[]
 for name,index,changes in [('source',0,[]),('mem-one',4,[(40,1)]),('file-one',4,[(32,1),(40,1)]),('rounded-empty',4,[(16,65),(24,65)]),('only-empty',3,[(32,0),(40,0)])]:
  b=bytearray(base)
  for off,val in changes:struct.pack_into('<Q',b,64+56*index+off,val)
  f=d/name;f.write_bytes(b);paths.append(name)
 r=subprocess.run([a.lean,'--run',a.probe,*paths],check=True,capture_output=True,text=True,cwd=d,env=dict(os.environ,LEAN_PATH=str(a.library)))
 for line in [l for l in r.stdout.splitlines() if l.startswith(' Except.ok [')]:
  assert line.count('65536')==line.count('32768')==line.count('16384')==line.count('8192')==line.count('4096')==1
 assert r.stdout.count('true)')==10 and r.stdout.count('conflicting page backing')==2
 report=r.stdout
 if a.editor:
  for req in ['/tmp/ld.so','ld-linux-x86-64.so.2']:
   dest=d/'emitted'
   subprocess.run([a.editor,'--set-interpreter',req,'--output',dest,d/'source'],check=True)
   read=subprocess.check_output([a.editor,'--print-interpreter',dest])
   assert read==req.encode()+b'\n'
   z=subprocess.run([a.lean,'--run',a.probe,'emitted'],check=True,capture_output=True,text=True,cwd=d,env=dict(os.environ,LEAN_PATH=str(a.library))).stdout
   assert z.count('true)')==5 and z.count('1, [64]')==5 and z.count('no supported page size')==2
   report += req+'\n'+z
 a.output.write_text(report)
