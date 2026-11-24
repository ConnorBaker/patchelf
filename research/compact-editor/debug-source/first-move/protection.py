"""Read the process permissions of the active DYNAMIC and PHT after loader startup."""
from pathlib import Path
import sys, tempfile, struct
from packages import table, run
CODE=r'''
#define _GNU_SOURCE
#include <elf.h>
#include <stdio.h>
#include <stdint.h>
#include <sys/auxv.h>
static int writable(void *p){
  FILE *maps=fopen("/proc/self/maps","r");
  if(!maps)return -2;
  char line[512], flags[5];unsigned long lo,hi;
  while(fgets(line,sizeof(line),maps))if(sscanf(line,"%lx-%lx %4s",&lo,&hi,flags)==3 && lo<=(uintptr_t)p && (uintptr_t)p<hi){fclose(maps);return flags[1]=='w';}
  fclose(maps);return -1;
}
int main(){
  Elf64_Phdr *ph=(void*)getauxval(AT_PHDR); size_t n=getauxval(AT_PHNUM);
  unsigned long bias=0,dyn=0,debug=~0ul;
  for(size_t i=0;i<n;++i){if(ph[i].p_type==PT_PHDR)bias=(uintptr_t)ph-ph[i].p_vaddr;if(ph[i].p_type==PT_DYNAMIC)dyn=ph[i].p_vaddr;}
  Elf64_Dyn *d=(void*)(bias+dyn);
  for(size_t i=0;d[i].d_tag;++i)if(d[i].d_tag==DT_DEBUG) debug=d[i].d_un.d_ptr!=0;
  printf("%ld %d %d\n",(long)debug,writable(d),writable(ph));
}
'''
def cases(tmp, tools):
 for protection in ('relro','norelro'):
  for first in ('separate-code','noseparate-code'):
   path=tmp/'main'
   run('cc','-fPIE','-pie','-fuse-ld=bfd',f'-Wl,-z,{protection},-z,{first},--spare-dynamic-tags=1','-x','c','-','-o',path,data=CODE)
   b=bytearray(path.read_bytes());i,d,_,old,spare=table(b)
   assert not spare
   k=next(i for i,(t,_) in enumerate(old) if t==21)
   struct.pack_into('<Q',b,d[2]+16*k,16);path.write_bytes(b)
   original=run(path).stdout.strip()
   assert original==('-1 1 0' if protection=='norelro' else '-1 0 0')
   print(protection,first,'original',original)
   for label,tool in tools:
    for keep in (False,True):
     out=tmp/'new';out.write_bytes(b'sentinel');out.chmod(0o755)
     q=run(tool,*(['--no-clobber-old-sections'] if keep else []),'--add-debug-tag','--output',out,path,check=False)
     expected=label=='c++' or (label=='candidate' and protection=='norelro')
     assert (q.returncode==0)==expected,(label,protection,first,keep,q.stderr)
     if q.returncode:
      assert out.read_bytes()==b'sentinel';print(protection,first,label,keep,q.stderr.strip())
     else:
      result=run(out).stdout.strip()
      assert result=='1 1 0'
      print(protection,first,label,keep,result)
if __name__=='__main__':
 tools=list(zip(('c++','before','candidate'),map(lambda s:Path(s).resolve(),sys.argv[1:])))
 with tempfile.TemporaryDirectory() as d: cases(Path(d),tools)
