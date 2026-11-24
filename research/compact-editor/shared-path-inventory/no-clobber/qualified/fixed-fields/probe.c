#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv) {
  void *h=dlopen(argv[1],RTLD_NOW);
  if (!h) { puts(dlerror());return 1; }
  int (*ordinary)(void)=dlsym(h,"api"),(*versioned)(void)=dlvsym(h,"api","V1");
  if (!ordinary) return 2;
  printf("%d %d\n",ordinary(),versioned?versioned():-1);
}
