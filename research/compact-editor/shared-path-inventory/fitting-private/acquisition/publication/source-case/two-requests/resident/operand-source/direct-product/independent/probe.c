#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    Dl_info owner;
    void *fn = dlsym(lib, argv[2]);
    if (!fn || !dladdr(fn, &owner) || strcmp(owner.dli_fname, argv[1])) return 2;
    if (!strcmp(argv[2], "answer")) {
        printf("%d\n", ((int (*)(void)) fn)());
    } else {
        int status;
        char *result = ((char *(*)(const char *, char *, size_t *, int *)) fn)("_Z3foov", NULL, NULL, &status);
        if (!result || status) return 3;
        puts(result);
        free(result);
    }
    return 0;
}
