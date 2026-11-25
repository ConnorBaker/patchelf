#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>

static uintptr_t coordinate(const char *key)
{
    const char *value = getenv(key);
    if (!value) abort();
    return strtoull(value, NULL, 0);
}

static ElfW(Dyn) *slot(ElfW(Dyn) *d, long tag)
{
    for (; d->d_tag != DT_NULL; ++d)
        if (d->d_tag == tag) return d;
    return NULL;
}

__attribute__((constructor)) static void observe(void)
{
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR);
    ElfW(Dyn) *active = NULL;
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i)
        if (ph[i].p_type == PT_DYNAMIC) active = (void *)ph[i].p_vaddr;
    if (!active) abort();
    ElfW(Dyn) *original = (void *)coordinate("DYNAMIC_ROOT");
    uintptr_t *first = (void *)slot(active, DT_FINI_ARRAY)->d_un.d_ptr;
    size_t count = slot(active, DT_FINI_ARRAYSZ)->d_un.d_val / sizeof(*first);
    if (count != 1 && count != 2) abort();
    uintptr_t *old = (void *)coordinate("ARRAY_CELL");
    volatile unsigned char *zero = (void *)coordinate("BSS_START");
    size_t size = coordinate("BSS_SIZE"), nonzero = 0;
    for (size_t i = 0; i < size; ++i) nonzero += zero[i] != 0;
    ElfW(Dyn) *origdebug = slot(original, DT_DEBUG), *debug = slot(active, DT_DEBUG);
    if (!origdebug || !debug) abort();
    fprintf(stderr, "%zu %lu %lu %lu %d %d %d %d %zu\n", count,
            (unsigned long)first, (unsigned long)first[count - 1], (unsigned long)*old,
            first + count - 1 == old, active == original, origdebug == debug, debug->d_un.d_ptr != 0, nonzero);
}
