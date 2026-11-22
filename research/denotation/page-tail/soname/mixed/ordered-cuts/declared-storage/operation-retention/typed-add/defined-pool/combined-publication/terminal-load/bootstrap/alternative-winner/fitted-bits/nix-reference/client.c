#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char **argv) {
  if (argc != 5 && argc != 6) return 2;
  void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
  if (!lib) {fprintf(stderr,"%s\n",dlerror());return 3;}
  int (*fn)(void)=(int (*)(void))dlsym(lib,argv[2]);
  if (!fn) {fprintf(stderr,"%s\n",dlerror());return 4;}
  struct link_map *map;
  if (dlinfo(lib,RTLD_DI_LINKMAP,&map)) return 5;
  struct link_map *entry=map;
  while(entry->l_prev) entry=entry->l_prev;
  for(;entry;entry=entry->l_next) if(strstr(entry->l_name,"-libseccomp-2.6.1-lib/")) return 8;
  uintptr_t address=map->l_addr + strtoull(argv[3],NULL,0);
  unsigned char byte=*(volatile const unsigned char*)address;
  unsigned mask= strtoul(argv[4],NULL,0);
  int result=fn();
  printf("%d %u %u\n",result,byte&mask,mask);
  if(result != 42 || ((byte ^ 115) & mask)) return 6;
  if (argc==6) {
    const volatile unsigned char *p=(const volatile unsigned char *)(address+1);
    for(unsigned i=0; i<31; ++i) if (p[i]!=(unsigned char)argv[5][i]) return 7;
  }
  return dlclose(lib)!=0;
}
