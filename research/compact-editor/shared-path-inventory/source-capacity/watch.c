#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *ds = dlopen(argv[1], RTLD_NOW);
    if (!ds) return 3;
    int (*foo)(void) = dlsym(ds, "foo");
    int *v = dlsym(ds, "a_symbol_name");
    Dl_info info;
    if (!v || !foo || !dladdr(foo, &info)) return 4;
    *v = 73;
    const unsigned char *p = (unsigned char *)info.dli_fbase + strtoul(argv[2], 0, 0);
    printf("%d ", foo());
    for (int i = 0; i < sizeof("a_symbol_name"); ++i) printf("%02x", p[i]);
    puts("");
}
