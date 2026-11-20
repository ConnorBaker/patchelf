#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
  if (argc != 3) return 1;
  void *file = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
  if (!file) return fprintf(stderr,"%s\n",dlerror()),2;
  const char *(*version)(void) = dlsym(file,"zlibVersion");
  unsigned long (*flags)(void) = dlvsym(file,"zlibCompileFlags","ZLIB_1.2.0.2");
  if (!version || !flags) return 3;
  if (dlopen(argv[2],RTLD_NOLOAD|RTLD_NOW) != file) return 4;
  if (dlvsym(file,"zlibCompileFlags","ZLIB_1.2.9") != NULL) return 5;
  printf("zlibVersion=%s zlibCompileFlags@ZLIB_1.2.0.2=%lu\n",version(),flags());
  return 0;
}
