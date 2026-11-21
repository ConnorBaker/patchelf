from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,sys,subprocess
q,loader,kit=map(Path,sys.argv[1:4])
with TemporaryDirectory() as tmp:
 w=Path(tmp)
 for k in ['lib','a','b']: (w/k).mkdir()
 shutil.copyfile(loader,w/'lib/ld-linux.so.2');(w/'lib/ld-linux.so.2').chmod(0o755)
 shutil.copyfile(kit/'old.so',w/'b/libchoice.so')
 def guest(f):
  o=w/'app'
  shutil.copyfile(f,o); o.chmod(0o755)
  return [subprocess.run([q,'-L',w,*mode,o],cwd=w,env={'LC_ALL':'C','PATH':'/usr/bin:/bin'},capture_output=True).returncode for mode in [[],['-E','LD_BIND_NOW=1']]]
 for name in sys.argv[4:]:
  f=Path(name)
  for operand in ['VER_2','a']:
   g=w/'a'/operand
   shutil.copyfile(kit/'both.so',g)
   dst=Path(name+'-'+operand+'.actual')
   before,after=guest(f),guest(dst)
   g.unlink()
   withdraw=guest(dst)
   print(f.name,operand,before,after,withdraw)
   if (before,after,withdraw)!=([35,35],[88,88],[127,127]):raise ValueError(f)
