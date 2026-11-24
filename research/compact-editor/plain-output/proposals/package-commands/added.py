from pathlib import Path
import hashlib,json,os,sys,tempfile,subprocess,stat
sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'editor/tests'))
if len(sys.argv)!=6: raise SystemExit('pass upstream, selected, all-output, copy-with-printers and ADD-only executables')
from comparison import library,sections,run
with tempfile.TemporaryDirectory() as work:
 d=Path(work)
 old='libprior.so.1';new='libgraft.so.1'
 library(d/old,'int prior(void){return 17;}', '-Wl,-soname,'+old)
 library(d/new,'int graft(void){return 73;}', '-Wl,-soname,'+new)
 src=d/'client.so';library(src,'extern int prior(void); int reach(void){return prior();}', '-L'+str(d),'-Wl,-rpath,$ORIGIN,--no-as-needed,--spare-dynamic-tags=1','-l:'+old)
 main=d/'guest';run(['cc','-x','c','-','-ldl','-o',main],data='''
#include <dlfcn.h>
#include <stdio.h>
int main(int c,char**v){void *h=dlopen(v[1],RTLD_NOW);if(!h){puts(dlerror());return 1;}
int(*a)(void)=dlsym(h,"reach"),(*b)(void)=dlsym(h,"graft");
printf("%d %d\\n",a?a():0,b?b():0);return 0;}
''')
 snap=src.read_bytes();rows=sections(snap)[2];dyn=next(s for s in rows if s[1]==6);pool=rows[dyn[6]]
 stamp=1000000000000000000;os.utime(src,ns=(stamp,stamp))
 assert run([main,src]).stdout=='17 0\n'
 for label,tool in zip(['reference','prior','all_output','copy_only','flag_only'],[Path(x).resolve() for x in sys.argv[1:]]):
  out=d/'published';out.write_bytes(b'old destination');out.chmod(0o640);os.utime(out,ns=(stamp,stamp))
  req=['--print-needed','--no-clobber-old-sections','--add-needed',new,'--output',out,src]
  p=run([tool,*req],ok=False);print(label,'return',p.returncode,'stdout',repr(p.stdout),'stderr',p.stderr.strip(),flush=True)
  assert p.stdout==old+'\n' and src.read_bytes()==snap and src.stat().st_mtime_ns==stamp
  if label=='prior':
   assert p.returncode and out.read_bytes()==b'old destination' and out.stat().st_mtime_ns==stamp
   continue
  assert not p.returncode
  result=out.read_bytes()
  assert run([tool,'--print-needed',out]).stdout==new+'\n'+old+'\n'
  assert run([tool,'--print-rpath',out]).stdout=='$ORIGIN\n'
  assert all(result[s[4]:s[4]+s[5]]==snap[s[4]:s[4]+s[5]] for s in [dyn,pool])
  assert run([main,out]).stdout=='17 73\n'
  hidden=d/'withdrawn';(d/new).rename(hidden)
  try:
   assert run([main,src]).stdout=='17 0\n'
   missing=run([main,out],ok=False);assert missing.returncode and new in missing.stdout
  finally:hidden.rename(d/new)
  print(label,'size',len(result),'mode',oct(stat.S_IMODE(out.stat().st_mode)),'updated mtime',out.stat().st_mtime_ns!=stamp,'guest 17 73; withdrawal fails; source 17 0; original .dynamic and .dynstr intact')
