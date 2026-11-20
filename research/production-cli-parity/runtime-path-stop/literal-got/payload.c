#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *obj = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    struct link_map *map = NULL;
    if (!obj || dlinfo(obj, RTLD_DI_LINKMAP, &map)) return 2;
    const ElfW(Phdr) *table = NULL;
    int count = dlinfo(obj, RTLD_DI_PHDR, &table);
    if (count <= 0) return 3;
    for (int i = 0; i < count; ++i) {
        if (table[i].p_type != 0x60000042) continue;
        unsigned char *at = (unsigned char *)(map->l_addr + table[i].p_vaddr);
        printf("%lu %u %u\n", (unsigned long)table[i].p_vaddr, *at,
               *(unsigned char *)map->l_ld);
        return 0;
    }
    return 4;
}
