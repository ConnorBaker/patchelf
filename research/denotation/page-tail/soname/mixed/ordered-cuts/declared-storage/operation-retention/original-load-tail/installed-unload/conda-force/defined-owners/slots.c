#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr,"%s\n",dlerror()); return 3; }
    struct link_map *m;
    if (dlinfo(h,RTLD_DI_LINKMAP,&m)) return 4;
    FILE *sites = fopen(argv[2],"r");
    if (!sites) return 5;
    unsigned long off;
    char name[160], ver[100];
    long addend;
    while (fscanf(sites,"%lx %159s %99s %ld",&off,name,ver,&addend)==4) {
        void *sym = dlvsym(h,name,ver);
        if (!sym || dlvsym(h,name,"PATCHELF_NONEXISTENT_1") != NULL) return 6;
        uintptr_t actual = *(uintptr_t *)(m->l_addr+off);
        Dl_info who;
        if (actual != (uintptr_t)sym + addend || !dladdr(sym,&who) ||
            (uintptr_t)who.dli_fbase != m->l_addr) return 7;
        printf("%lx %s@%s %lx\n",off,name,ver,(unsigned long)(actual-m->l_addr));
    }
    if (!feof(sites)) return 8;
    return 0;
}
