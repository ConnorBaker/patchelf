#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 2) return 4;
    void *object = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!object) { fprintf(stderr,"%s\n", dlerror()); return 3; }
    struct link_map *map = NULL;
    if (dlinfo(object, RTLD_DI_LINKMAP, &map)) return 5;
    const ElfW(Sym) *symbols = NULL;
    const char *strings = NULL;
    const ElfW(Word) *hash = NULL;
    size_t size = 0;
    for (ElfW(Dyn) *d = map->l_ld; d->d_tag; ++d) {
        if (d->d_tag == DT_SYMTAB) symbols = (const void *)d->d_un.d_ptr;
        if (d->d_tag == DT_STRTAB) strings = (const void *)d->d_un.d_ptr;
        if (d->d_tag == DT_HASH) hash = (const void *)d->d_un.d_ptr;
        if (d->d_tag == DT_STRSZ) size = d->d_un.d_val;
    }
    if (!symbols || !strings || !hash || hash[1] < 2) return 6;
    const ElfW(Sym) zero = {0};
    if (memcmp(symbols, &zero, sizeof zero)) return 7;
    const ElfW(Word) name = symbols[1].st_name;
    if (name >= size || !memchr(strings + name, 0, size-name)) return 8;
    printf("count=%u ordinal=1 nameIndex=%u name=%s\n", hash[1], name, name ? strings+name : "<NoName>");
    dlclose(object);
    return 0;
}
