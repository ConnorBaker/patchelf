#!/bin/sh
set -eu
mkdir -p source/lib
cat >library.c <<'C'
int relocationValue(void) { return 73; }
C
cat >main.c <<'C'
#include <stdio.h>
extern int relocationValue(void);
int main(void) { printf("provider %d\n", relocationValue()); return 0; }
C
cc -g -O0 "-fdebug-prefix-map=$PWD=/pkg" -fPIC -c library.c -o object.o
cc -g -O0 -fuse-ld=bfd -shared object.o -Wl,-soname,liboutput-example.so.1 -o dso.full
ln -s ../../dso.full source/lib/liboutput-example.so.1
cc -g -O0 "-fdebug-prefix-map=$PWD=/pkg" -fuse-ld=bfd -fPIE -pie main.c -Lsource/lib -l:liboutput-example.so.1 -Wl,-rpath,'$ORIGIN/lib' -o app.full
for n in app dso; do
  objcopy --only-keep-debug "$n.full" "$n.debug"
  strip --strip-all -o "$n.stripped" "$n.full"
  objcopy --add-gnu-debuglink="$n.debug" "$n.stripped" "$n.linked"
  objcopy --strip-section-headers "$n.full" "$n.sectionless"
done
cat >call.c <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  if (argc != 2) return 1;
  void *h = dlopen(argv[1], RTLD_NOW);
  double (*f)(double) = h ? dlsym(h,"cos") : NULL;
  Dl_info info;
  char file[PATH_MAX];
  if (!f || !dladdr(f,&info) || !realpath(info.dli_fname,file)) return 2;
  printf("%.0f %s\n", f(0.0), file);
  return 0;
}
C
cc call.c -ldl -o call
