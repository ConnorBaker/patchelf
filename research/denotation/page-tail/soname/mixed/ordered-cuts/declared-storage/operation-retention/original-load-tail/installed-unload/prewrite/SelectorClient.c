#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
  if (argc != 3) return 1;
  void *real = dlopen(argv[1], RTLD_NOW);
  if (!real) return 2;
  void *name = dlopen(argv[2], RTLD_NOW|RTLD_NOLOAD);
  if (!name) {puts(dlerror()); return 3;}
  printf("same linked object = %d\n", real == name);
  return real != name;
}
