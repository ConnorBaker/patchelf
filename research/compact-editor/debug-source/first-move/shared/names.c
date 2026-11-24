#define _GNU_SOURCE
#include <link.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    struct link_map *m;
    const ElfW(Phdr) *ph;
    if (!h || dlinfo(h, RTLD_DI_LINKMAP, &m)) return 2;
    int n = dlinfo(h, RTLD_DI_PHDR, &ph);
    if (n < 1) return 3;
    uintptr_t word = 0, size = 0;
    for (ElfW(Dyn) *d = m->l_ld; d->d_tag; ++d) {
        if (d->d_tag == DT_STRTAB) word = d->d_un.d_ptr;
        if (d->d_tag == DT_STRSZ) size = d->d_un.d_val;
    }
    uintptr_t addr = 0;
    for (int candidate = 0; candidate < 2; ++candidate) {
        uintptr_t p = word + (candidate ? m->l_addr : 0);
        for (int i = 0; i < n; ++i) {
            uintptr_t lo = m->l_addr + ph[i].p_vaddr;
            if (ph[i].p_type == PT_LOAD && (ph[i].p_flags & PF_R) &&
                p >= lo && p - lo <= ph[i].p_filesz && size <= ph[i].p_filesz - (p - lo)) {
                if (addr && addr != p) return 4;
                addr = p;
            }
        }
    }
    if (!addr) return 5;
    for (ElfW(Dyn) *d = m->l_ld; d->d_tag; ++d) {
        if (d->d_tag != DT_NEEDED && d->d_tag != DT_SONAME) continue;
        uintptr_t i = d->d_un.d_val;
        if (i >= size || !memchr((const char *)addr+i, 0, size-i)) return 6;
        printf("%ld %s\n", (long)d->d_tag, (const char *)addr+i);
    }
}
