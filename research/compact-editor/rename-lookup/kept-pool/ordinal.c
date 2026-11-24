#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
unsigned int la_version(unsigned int v) { return LAV_CURRENT; }
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {return LA_FLG_BINDFROM|LA_FLG_BINDTO;}
uintptr_t la_symbind64(Elf64_Sym *sym,unsigned int ndx,uintptr_t *ref,uintptr_t *def,unsigned int *fl,const char *name) {
  if (!strcmp(name,"vapi") || !strcmp(name,"new_versioned_provider")) {
    char buf[64];
    int n=snprintf(buf,sizeof buf,"audit %s %u\n",name,ndx);
    if (n > 0) { ssize_t wrote = write(2,buf,(size_t)n); (void)wrote; }
  }
  return sym->st_value;
}
