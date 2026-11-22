#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uintptr_t sample;

static void describe(const char *role, uintptr_t base, const ElfW(Dyn) *dyn) {
    uintptr_t str = 0;
    const ElfW(Dyn) *path = NULL;
    size_t n = 0;
    while (n < 64 && dyn[n].d_tag != DT_NULL) {
        if (dyn[n].d_tag == DT_STRTAB) str = dyn[n].d_un.d_ptr;
        if (dyn[n].d_tag == DT_RUNPATH || dyn[n].d_tag == DT_RPATH) path = &dyn[n];
        ++n;
    }
    if (n == 64 || str == 0) exit(84);
    if (str < base) str += base;
    printf("%s dynamic=0x%lx path=%s\n", role, (unsigned long)((uintptr_t)dyn - base),
           path ? (const char *)(str + path->d_un.d_val) : "(absent)");
}

static int visit(struct dl_phdr_info *info, size_t size, void *unused) {
    (void)size;
    (void)unused;
    if (info->dlpi_addr != _r_debug.r_ldbase) return 0;
    struct link_map *map = _r_debug.r_map;
    while (map && map->l_addr != info->dlpi_addr) map = map->l_next;
    if (!map) exit(81);
    if (sample) printf("watched=0x%lx value=%u\n", (unsigned long)sample, *(const unsigned char *)(map->l_addr + sample));
    describe("link_map", map->l_addr, map->l_ld);
    for (size_t i = 0; i < info->dlpi_phnum; ++i) {
        if (info->dlpi_phdr[i].p_type != PT_DYNAMIC) continue;
        const ElfW(Dyn) *p = (const void *)(info->dlpi_addr + info->dlpi_phdr[i].p_vaddr);
        describe("dl_iterate_phdr", info->dlpi_addr, p);
        return 1;
    }
    exit(82);
}

int main(int argc, char **argv) {
    if (argc == 2) sample = strtoul(argv[1], NULL, 0);
    return dl_iterate_phdr(visit, NULL) == 1 ? 0 : 83;
}
