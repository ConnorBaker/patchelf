#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *path = realpath(argv[1], NULL);
    if (!path) return 3;
    void *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!library) { fprintf(stderr, "%s\n", dlerror()); return 4; }
    int (*run)(void) = (int (*)(void)) dlsym(library, "_ZSt19uncaught_exceptionsv");
    Dl_info source;
    if (!run || !dladdr((void *)run, &source) || strcmp(source.dli_fname, path)) return 5;
    printf("std::uncaught_exceptions() = %d\n", run());
    return dlclose(library);
}
