#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **av) {
  void *lib = dlopen(av[1], RTLD_NOW | RTLD_LOCAL);
  if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
  if (argc == 3) {
    int (*f)(void) = dlsym(lib, av[2]);
    if (f) printf("%d\n", f()); else puts("absent");
    return 0;
  }
  struct link_map *m;
  if (dlinfo(lib, RTLD_DI_LINKMAP, &m)) return 2;
  const ElfW(Sym) *syms = NULL;
  const char *strings = NULL;
  for (ElfW(Dyn) *d = m->l_ld; d->d_tag; ++d) {
    if (d->d_tag == DT_STRTAB) strings = (void *)d->d_un.d_ptr;
    if (d->d_tag == DT_SYMTAB) syms = (void *)d->d_un.d_ptr;
  }
  size_t i = strtoul(av[3],NULL,0);
  if (!syms || !strings) return 3;
  void *found = dlsym(lib,av[2]);
  if (!found && argc == 4) return 4;
  if (argc == 4) {
    printf("%s %d\n",strings+syms[i].st_name,(size_t)found == m->l_addr+syms[i].st_value);
    return 0;
  }
  typedef int (*fn)(void);
  fn v1 = dlvsym(lib,av[2],"V1"), v2 = dlvsym(lib,av[2],"V2");
  fn *stored = dlsym(lib,"stored");
  if ((argc == 5 && (!v1 || !v2)) || !stored || dlsym(lib,av[4])) return 5;
  printf("%d %d %d %d %s\n",found ? ((fn)found)() : -1,v1 ? v1() : -1,v2 ? v2() : -1,(*stored)(),strings+syms[i].st_name);
}
