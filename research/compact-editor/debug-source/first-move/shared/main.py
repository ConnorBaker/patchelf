import sys
from pathlib import Path
from packages import run,table
from debug_move import OBSERVER

def compare(d,tools):
 libc=d/"libc.so.6"
 if not libc.exists():libc.symlink_to(Path(run("cc","-print-file-name=libc.so.6").stdout.strip()).resolve())
 lib=d/'provider.so'
 run('cc','-nostdlib','-shared','-fPIC','-Wl,-soname,provider.so','-x','c','-','-o',lib,data='int value(void){return 73;}')
 extra=d/'libextra.so'
 run('cc','-shared','-fPIC','-Wl,-soname,libextra.so','-x','c','-','-o',extra,
  data='#include <stdlib.h>\n__attribute__((constructor)) static void seen(void){setenv("EXTRA","seen",1);}')
 for protect in ('relro','norelro'):
  raw=d/(protect+'.exe'); edited=d/'newexe'
  run('cc','-pie','-fPIE','-fuse-ld=bfd',f'-Wl,-z,{protect},-z,separate-code,--spare-dynamic-tags=1','-Wl,-rpath,$ORIGIN','-x','c','-','-x','none',
     '-L'+str(d),'-l:provider.so','-ldl','-o',raw,data=OBSERVER.replace('    void *h=', '    extern int value(void); if(value()!=73)return 9;printf("extra%d ",getenv("EXTRA")!=NULL);\n    void *h='))
  def observed(f):
   _,d,_,rows,spare=table(f.read_bytes())
   return run(f,'-',str(next(v for t,v in rows if t==5))).stdout.strip()
  assert table(raw.read_bytes())[-1]==0 and observed(raw)==f'extra0 1 {int(protect=="norelro")} 1'
  for label,tool in tools:
   for keep in (False,True):
    for action in (['--add-needed','libextra.so'],['--set-soname','librenamed.so'],['--add-needed','libextra.so','--no-default-lib']):
     edited.write_bytes(b'sentinel');edited.chmod(0o755)
     event=run(tool,*(['--no-clobber-old-sections'] if keep else []),*action,'--output',edited,raw,check=False)
     if event.returncode: assert edited.read_bytes()==b'sentinel';print(protect,label,keep,action,'refused',event.stderr.strip());continue
     result=observed(edited);print(protect,label,keep,action,result)
     if '--add-needed' in action:
      assert result.startswith('extra1')
      temp=extra.with_suffix('.away');extra.rename(temp)
      try:
       missing=run(edited,'-','0',check=False); assert missing.returncode and 'libextra.so' in missing.stderr
      finally: temp.rename(extra)
if __name__=='__main__':compare(Path(sys.argv[1]),list(zip(['c++','prior','trial'],(Path(a) for a in sys.argv[2:]))))
