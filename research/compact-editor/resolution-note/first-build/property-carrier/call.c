#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv) {
    void *h = dlopen(argv[1],RTLD_NOW);
    if (!h) { fputs(dlerror(), stderr); return 2; }
    const char *(*value)(void) = dlsym(h,"package_version");
    void *z = dlsym(h,"zlibVersion");
    Dl_info origin;
    if (!value || !z || !dladdr(z,&origin)) return 3;
    if (argc > 2) {
        unsigned char *count = dlsym(h,"declared_byte");
        if (!count) return 4;
        printf("%u\n",*count);
    } else printf("%s %s\n",value(),origin.dli_fname);
    return 0;
}
