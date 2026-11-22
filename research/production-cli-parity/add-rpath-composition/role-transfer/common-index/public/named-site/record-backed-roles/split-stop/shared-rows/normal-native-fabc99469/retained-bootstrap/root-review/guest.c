#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void report(const char *kind, uintptr_t bias, const ElfW(Dyn) *table)
{
    const ElfW(Dyn) *path = NULL;
    uintptr_t strings = 0;
    for (size_t i = 0; i < 64; i++) {
        if (table[i].d_tag == DT_NULL) break;
        if (i == 63) exit(70);
        if (table[i].d_tag == DT_STRTAB) strings = table[i].d_un.d_ptr;
        if (table[i].d_tag == DT_RUNPATH) path = &table[i];
    }
    if (!strings) exit(71);
    if (strings < bias) strings += bias;
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) exit(72);
    char line[512], mode[8];
    unsigned long from, to;
    while (fgets(line, sizeof line, maps)) {
        if (sscanf(line, "%lx-%lx %7s", &from, &to, mode) != 3) continue;
        if (from <= (uintptr_t)table && (uintptr_t)table < to) {
            printf("%s %#lx %s %s\n", kind, (unsigned long)((uintptr_t)table - bias),
                   mode, path ? (char *)(strings + path->d_un.d_val) : "(absent)");
            fclose(maps);
            return;
        }
    }
    exit(73);
}

static int loader(struct dl_phdr_info *info, size_t size, void *data)
{
    (void)size;
    (void)data;
    if (info->dlpi_addr != _r_debug.r_ldbase) return 0;
    struct link_map *map = _r_debug.r_map;
    while (map && map->l_addr != info->dlpi_addr) map = map->l_next;
    if (!map) exit(74);
    report("link_map", map->l_addr, map->l_ld);
    for (int i = 0; i < info->dlpi_phnum; i++) {
        if (info->dlpi_phdr[i].p_type != PT_DYNAMIC) continue;
        report("program_header", map->l_addr,
               (const ElfW(Dyn) *)(map->l_addr + info->dlpi_phdr[i].p_vaddr));
        return 1;
    }
    exit(75);
}

int main(void)
{
    return dl_iterate_phdr(loader, NULL) == 1 ? 0 : 76;
}
