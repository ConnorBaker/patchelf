from pathlib import Path
import os,subprocess
q=Path('guest/usr/bin/qemu-i386-static').resolve()
root=Path('guest/cross-i386/prefix/usr/i686-linux-gnu').resolve()
ld=root/'lib/ld-linux.so.2'
for case in ['below','equal','unaltered']:
 for suffix in ['', '.normal','.sparse']:
  f=Path('data')/(case+suffix); f.chmod(0o755)
  lib=str(Path('lld').resolve())+':'+str(root/'lib')
  for cmd in [[q,'-L',root,'-E','LD_LIBRARY_PATH='+lib,f],[q,ld,'--inhibit-cache','--library-path',lib,f]]:
   r=subprocess.run(cmd,capture_output=True,text=True,timeout=8)
   print(case+suffix,'interp' if cmd[1]=='-L' else 'explicit',r.returncode,repr(r.stdout),repr(r.stderr[:140]))
