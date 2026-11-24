import sys, os, shutil, subprocess, hashlib
from pathlib import Path
d=Path(sys.argv[1]); q=Path(sys.argv[2]); cli=[d/'base',d/'editor/.lake/build/bin/patchelf']
interp='/lib/ld-linux-aarch64.so.1'; path='/foo:/bar:/xxxxxxxxxxxxxxx'
def run(*cmd):
 p=subprocess.run(cmd,capture_output=True,env={'PATH':os.defpath,'LC_ALL':'C'},timeout=20)
 return p.returncode,p.stdout,p.stderr
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for arch,unix,abi,libs in [('sh4','sh4','sh4-linux-gnu','lib'),('sparc','sparc32plus','sparc64-linux-gnu','lib32'),('alpha','alpha','alpha-linux-gnu','lib'),('ia64',None,'','')]:
 src=d/arch;before=run(cli[0],'--print-rpath',src);assert before==(0,b'\n',b'')
 if unix:
  root=d/('guest-'+arch);lib=root/'lib';lib.mkdir(parents=True,exist_ok=True)
  old=d/'sys/usr'/abi/libs
  libc='libc.so.6.1' if arch=='alpha' else 'libc.so.6'
  for f in ['ld-linux.so.2',libc]:shutil.copy2(old/f,lib/f)
  alt=root/interp[1:]
  if not alt.exists():alt.symlink_to('ld-linux.so.2')
  for mode in [[],['-E','LD_BIND_NOW=1']]:
   ok=run(q/('qemu-'+unix),'-L',root,*mode,src);assert ok==(0,b'Hello world\n',b''),ok
 copies=[]
 for i,tool in enumerate(cli):
  out=d/(arch+str(i)); note=d/(arch+str(i)+'p')
  args=['--page-size','4096','--set-interpreter',interp,'--set-rpath',path]
  assert run(tool,*args,'--output',out,src)==(0,b'',b'')
  assert run(tool,'--print-interpreter','--print-rpath',*args,'--output',note,src)==(0,run(tool,'--print-interpreter',src)[1]+b'\n',b'')
  copies.append(out.read_bytes()); assert copies[-1]==note.read_bytes()
  assert run(tool,'--print-rpath',out)==(0,(path+'\n').encode(),b'')
  if unix:
   for mode in [[],['-E','LD_BIND_NOW=1']]:
    actual=run(q/('qemu-'+unix),'-L',root,*mode,out);assert actual==(0,b'Hello world\n',b''),actual
 assert copies[0]==copies[1]
 print(arch,digest(src),digest(out),'lazy/eager' if unix else 'edited files only',flush=True)

for a, guest, suffix in [('sh4','sh4-linux-gnu','lib/libc.so.6'),('sparc','sparc64-linux-gnu','lib32/libc.so.6'),('alpha','alpha-linux-gnu','lib/libc.so.6.1')]:
 src=d/'sys/usr'/guest/suffix
 out=d/'untouched'
 for tool in cli:
  out.write_bytes(b'unchanged\n')
  actual=run(tool,'--print-needed','--set-rpath','$ORIGIN/../lib','--output',out,src)
  assert actual==(1,b'',b'patchelf: unsupported ELF relocation ABI\n') and out.read_bytes()==b'unchanged\n'
 print(a,digest(src),'libc refusal; destination preserved',flush=True)
