#define _GNU_SOURCE
#include <link.h>
#include <dlfcn.h>
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uintptr_t target;
static size_t alignm(size_t n,size_t a){return (n+a-1)&~(a-1);}
static void hex(const unsigned char *p,size_t n){for(size_t j=0;j<n;j++)printf("%02x",p[j]);}
static int notes(struct dl_phdr_info *o,size_t size,void *arg){
 if ((uintptr_t)o->dlpi_addr!=target) return 0;
 for(unsigned i=0;i<o->dlpi_phnum;i++){
  const ElfW(Phdr)*p=&o->dlpi_phdr[i];
  if(p->p_type!=PT_NOTE && p->p_type!=PT_GNU_PROPERTY)continue;
  const unsigned char *base=(void*)(target+p->p_vaddr);size_t n=p->p_filesz,a=p->p_align==8?8:4;
  for(size_t k=0;k+12<=n;){
   Elf64_Nhdr h; memcpy(&h,base+k,12);
   size_t b=k+12,c=alignm(b+h.n_namesz,a);
   if(c>n || h.n_descsz>n-c)break;
   printf("runtime %s %zu %u ",p->p_type==PT_NOTE?"NOTE":"PROPERTY",a,h.n_type);
   hex(base+b,h.n_namesz); putchar(' '); hex(base+c,h.n_descsz); putchar('\n');
   k=alignm(c+h.n_descsz,a);
  }
 } return 1;
}
int main(int n,char **v){
 if(n!=3)return 64;void *h=dlopen(v[1],RTLD_NOW);if(!h){fprintf(stderr,"%s\n",dlerror());return 1;}
 struct link_map *m=NULL;if(dlinfo(h,RTLD_DI_LINKMAP,&m))return 2;target=m->l_addr;dl_iterate_phdr(notes,NULL);
 const char *(*get)(void)=dlsym(h,v[2]);void *z=dlsym(h,"zlibVersion");Dl_info di;char actual[4096];
 if(!get||!z||!dladdr(z,&di)||!realpath(di.dli_fname,actual))return 3;
 printf("provider %s %s\n",get(),actual);return 0;
}
