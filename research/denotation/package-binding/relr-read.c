#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/auxv.h>
#include <unistd.h>

/* The four matched LLD executables share the packed __dso_handle input at 0x30e48. */
__attribute__((constructor)) static void observe(void) {
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR), *dyn = NULL;
    uintptr_t base = 0;
    for (unsigned i = 0; i < getauxval(AT_PHNUM); ++i) {
        if (ph[i].p_type == PT_PHDR) base = (uintptr_t)ph - ph[i].p_vaddr;
        if (ph[i].p_type == PT_DYNAMIC) dyn = ph + i;
    }
    uintptr_t debug = (uintptr_t)dlsym(RTLD_DEFAULT, "_r_debug");
    if (!dyn || !debug || !base) _exit(81);
    const ElfW(Dyn) *rows = (void *)(base + dyn->p_vaddr);
    for (unsigned i = 0; i < dyn->p_filesz / sizeof(*rows) && rows[i].d_tag; ++i) {
        if (rows[i].d_tag != DT_DEBUG) continue;
        uintptr_t watched = *(const volatile uintptr_t *)(base + 0x30e48);
        uintptr_t slot = rows[i].d_un.d_ptr;
        fprintf(stderr, "RELR %lx %lx %lx %d %d\n", (unsigned long)base, (unsigned long)watched,
                (unsigned long)((uintptr_t)&rows[i].d_un.d_ptr - base), slot == debug, slot == debug + base);
        return;
    }
    _exit(82);
}
