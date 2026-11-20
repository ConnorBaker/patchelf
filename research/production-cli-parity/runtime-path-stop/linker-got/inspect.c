#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int main(int ac,char **av) {
    if (ac!=3) return 1;
    void *lib=dlopen(av[2],(!strcmp(av[1],"now")?RTLD_NOW:RTLD_LAZY)|RTLD_LOCAL);
    if (!lib) { fprintf(stderr,"%s\n",dlerror()); return 2; }
    struct link_map *m;
    if (dlinfo(lib, RTLD_DI_LINKMAP, &m)) return 3;
    int (*call)(void)=dlsym(lib,"stub");
    unsigned long (*designated)(void)=dlsym(lib,"designated_word");
    unsigned long (*literal)(void)=dlsym(lib,"literal_word");
    if (!call || !designated || !literal) return 4;
    printf("%lu %lu %lu %d\n",(unsigned long)((uintptr_t)m->l_ld-m->l_addr),designated(),literal(),call());
    return 0;
}
