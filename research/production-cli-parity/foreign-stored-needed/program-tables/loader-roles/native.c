#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) { fputs(dlerror(), stderr); return 1; }
    struct link_map *map;
    const ElfW(Phdr) *table;
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map) != 0) return 3;
    int count = dlinfo(handle, RTLD_DI_PHDR, &table);
    if (count <= 0) return 4;
    printf("%zu %d\n", (size_t)((uintptr_t)table-map->l_addr),count);
    return 0;
}
