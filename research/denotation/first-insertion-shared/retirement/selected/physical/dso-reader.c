#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    struct link_map *map;
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map)) return 4;
    const ElfW(Phdr) *table;
    int count = dlinfo(handle, RTLD_DI_PHDR, &table);
    void *(*where)(void) = dlsym(handle, "where");
    int (*call)(void) = dlsym(handle, "call");
    if (!where || !call) return 5;
    uintptr_t addr = (uintptr_t)where() - map->l_addr;
    for (int i = 0; i < count; ++i) {
        const ElfW(Phdr) *p = table + i;
        if (p->p_type != PT_LOAD || addr < p->p_vaddr || addr - p->p_vaddr >= p->p_memsz) continue;
        printf("%d %lu %lu %d\n", i, p->p_vaddr, p->p_paddr, call());
        return 0;
    }
    return 6;
}
