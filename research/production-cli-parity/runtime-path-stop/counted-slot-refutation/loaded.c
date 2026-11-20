#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *h = dlopen(argv[1], RTLD_NOW|RTLD_LOCAL);
    struct link_map *m;
    if (!h || dlinfo(h, RTLD_DI_LINKMAP, &m)) return 3;
    dlerror();
    if (!dlsym(h, "stub") || dlerror()) return 5;
    const unsigned char *pool = NULL;
    size_t size = 0, n = strtoul(argv[2], NULL, 10);
    for (ElfW(Dyn) *r = m->l_ld; r->d_tag; ++r) {
        if (r->d_tag == DT_STRTAB) pool = (const void *)r->d_un.d_ptr;
        if (r->d_tag == DT_STRSZ) size = r->d_un.d_val;
    }
    for (ElfW(Dyn) *r = m->l_ld; r->d_tag; ++r) {
        if (r->d_tag != DT_RPATH && r->d_tag != DT_RUNPATH) continue;
        size_t i = r->d_un.d_val;
        if (!pool || i > size) return 4;
        printf("%ld ", (long)r->d_tag);
        for (size_t j=0; j<n && j<size-i; ++j) printf("%02x",pool[i+j]);
        puts("");
    }
    return dlclose(h);
}
