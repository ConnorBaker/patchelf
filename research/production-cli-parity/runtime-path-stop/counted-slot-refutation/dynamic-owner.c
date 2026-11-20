#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!handle) return 3;
    struct link_map *map;
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map)) return 4;
    const unsigned char *symbol = dlsym(handle, "stub");
    if (!symbol) return 5;
    for (ElfW(Dyn) *d = map->l_ld; d->d_tag; ++d) {
        if (d->d_tag == DT_STRTAB) {
            uintptr_t pool = d->d_un.d_ptr;
            printf("%" PRIdPTR " %u\n", (intptr_t)(uintptr_t)symbol - (intptr_t)pool, *symbol);
            return dlclose(handle);
        }
    }
    return 6;
}
