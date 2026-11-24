#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *module = dlopen(argv[1], RTLD_NOW);
    if (!module) {
        puts(dlerror());
        return 1;
    }
    const char *(*probe)(void) = dlsym(module, "probe");
    Dl_info provider;
    if (!probe || !dladdr(dlsym(module, "zlibVersion"), &provider)) return 2;
    printf("%s\n%s\n", probe(), provider.dli_fname);
    return 0;
}
