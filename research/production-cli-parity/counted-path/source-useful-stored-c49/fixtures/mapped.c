#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
int main(int argc,char **argv){
 if(argc!=2)return 4;
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);if(!h){puts(dlerror());return 3;}
 struct link_map *m=NULL;if(dlinfo(h,RTLD_DI_LINKMAP,&m))return 5;
 const char *strings=NULL;
 for(ElfW(Dyn)*d=m->l_ld;d->d_tag;d++)if(d->d_tag==DT_STRTAB)strings=(const char*)d->d_un.d_ptr;
 if(!strings)return 6;
 for(ElfW(Dyn)*d=m->l_ld;d->d_tag;d++)if(d->d_tag==DT_RPATH||d->d_tag==DT_RUNPATH)printf("%lu %s\n",(unsigned long)d->d_tag,strings+d->d_un.d_val);
 return 0;
}
