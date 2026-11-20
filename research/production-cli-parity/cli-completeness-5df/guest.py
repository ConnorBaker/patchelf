"""Causal foreign-loader control: default libc versus explicitly supplied libc."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
from observations import read
p=argparse.ArgumentParser()
for key in ('library','candidate','upstream','assembler','linker','qemu','loader','glibc','tool-libs','assembly','work'):
 p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args()
for key,value in vars(a).items():setattr(a,key,value.resolve())
a.work.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LD_LIBRARY_PATH=str(a.tool_libs))
guestenv={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT')}
root=a.work/'root';(root/'lib/s390x-linux-gnu').mkdir(parents=True)
os.symlink(a.glibc/'libc.so.6',root/'lib/s390x-linux-gnu/libc.so.6')
obj=a.work/'client.o';client=a.work/'client'
subprocess.run([a.assembler,'-o',obj,a.assembly],env=env,check=True,capture_output=True)
subprocess.run([a.linker,'-dynamic-linker','/lib/ld64.so.1','--no-as-needed','--allow-shlib-undefined','-o',client,obj,a.library],env=env,check=True,capture_output=True)
records=[]
for tool in ('candidate','upstream'):
 for mode,args in [('path',['--set-rpath','/opt/package/lib']),('flag-first',['--no-default-lib','--set-rpath','/opt/package/lib']),('path-first',['--set-rpath','/opt/package/lib','--no-default-lib'])]:
  directory=a.work/(tool+'-'+mode);directory.mkdir();library=directory/'libz.so.1'
  subprocess.run([getattr(a,tool),*args,'--output',library,a.library],check=True,capture_output=True)
  for explicit in (False,True):
   path=str(directory)+((':'+str(a.glibc)) if explicit else '')
   cmd=[a.qemu,'-L',root,a.loader,'--inhibit-cache','--library-path',path]
   listing=subprocess.run([*cmd,'--list',client],env=guestenv,capture_output=True)
   call=subprocess.run([*cmd,client],env=guestenv,capture_output=True)
   flags=read(library.read_bytes())['runtime']['flags1']
   success=explicit or flags & 0x800 == 0
   if success:assert listing.returncode==0 and call.returncode==0,(tool,mode,explicit,listing.stderr,call.stderr)
   else:assert listing.returncode!=0 and call.returncode!=0 and b'libc.so.6' in call.stderr,(tool,mode,call.returncode,call.stderr)
   records.append({'tool':tool,'mode':mode,'explicit_libc':explicit,'runtime_flags1':flags,'success':success,'list_status':listing.returncode,'call_status':call.returncode,'list_stdout_hex':listing.stdout.hex(),'call_stderr_hex':call.stderr.hex(),'library_sha256':sha(library)})
(a.work/'results.json').write_text(json.dumps({'inputs':{key:sha(getattr(a,key)) for key in ('library','candidate','upstream','assembler','linker','qemu','loader','assembly')},'libc_sha256':sha(a.glibc/'libc.so.6'),'cases':records},indent=2)+'\n')
print(json.dumps({'cases':len(records),'expected_denials':sum(not r['success'] for r in records)}))
