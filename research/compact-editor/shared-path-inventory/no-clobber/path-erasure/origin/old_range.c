#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct range { uintptr_t base, offset, length; int seen; };

static int read_mapping(struct dl_phdr_info *info, size_t size, void *arg) {
    struct range *r = arg;
    (void)size;
    if (r->base != info->dlpi_addr) return 0;
    for (int i = 0; i < info->dlpi_phnum; ++i) {
        const ElfW(Phdr) *p = info->dlpi_phdr + i;
        if (p->p_type != PT_LOAD || !(p->p_flags & PF_R) ||
            r->offset < p->p_vaddr || r->offset - p->p_vaddr > p->p_memsz ||
            r->length > p->p_memsz - (r->offset - p->p_vaddr)) continue;
        const unsigned char *b = (const unsigned char *)(r->base + r->offset);
        for (size_t j = 0; j < r->length; ++j) printf("%02x", b[j]);
        r->seen = 1;
        break;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    struct link_map *m;
    if (dlinfo(h, RTLD_DI_LINKMAP, &m)) return 2;
    int (*call)(void) = dlsym(h, "observe");
    int (*witness)(void) = dlsym(h, "witness");
    if (!call) return 2;
    printf("%d %d ", call(), witness ? witness() : -1);
    struct range r = { m->l_addr, strtoull(argv[2], NULL, 10), strtoull(argv[3], NULL, 10), 0 };
    dl_iterate_phdr(read_mapping, &r);
    if (!r.seen) fputs("unmapped", stdout);
    putchar('\n');
    return 0;
}
