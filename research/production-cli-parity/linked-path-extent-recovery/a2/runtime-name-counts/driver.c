#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
int main(int argc,char **argv) {
    if (argc != 3) return 5;
    void *p = dlopen("./libcount-provider.so", RTLD_NOW|RTLD_GLOBAL);
    void *m = dlopen(argv[2], RTLD_NOW|RTLD_LOCAL);
    if (!p || !m) { puts(dlerror()); return 3; }
    const char *name = !strcmp(argv[1],"local") ? "local42" :
                       !strcmp(argv[1],"imports") ? "read_seen" : "export42";
    int (*call)(void) = dlsym(!strcmp(argv[1],"imports") ? p : m,name);
    int observed = call ? call() : -1;
    printf("%s=%d\n",name,observed);
    return observed == (!strcmp(argv[1],"local") ? -1 : 42) ? 0 : 2;
}
