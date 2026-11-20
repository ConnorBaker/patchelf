#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <link.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *obj = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!obj) { fputs(dlerror(), stderr); return 2; }
    struct link_map *map = NULL;
    if (dlinfo(obj, RTLD_DI_LINKMAP, &map)) return 3;
    uint64_t (*literal)(void) = dlsym(obj, "read_marker");
    uint64_t (*anchor)(void) = dlsym(obj, "read_root");
    if (!literal || !anchor) return 4;
    unsigned paths = 0;
    for (ElfW(Dyn) *row = map->l_ld; row->d_tag != DT_NULL; ++row)
        paths += row->d_tag == DT_RPATH || row->d_tag == DT_RUNPATH;
    printf("%" PRIu64 " %" PRIu64 " %" PRIuPTR " %u\n",
           literal(), anchor(), (uintptr_t)map->l_ld - map->l_addr, paths);
    return 0;
}
