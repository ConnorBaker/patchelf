#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <unistd.h>

__attribute__((constructor)) static void observe(void) {
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR), *rx = NULL, *reader = NULL;
    uintptr_t bias = 0;
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i) {
        if (ph[i].p_type == PT_PHDR) bias = (uintptr_t)ph - ph[i].p_vaddr;
        if (ph[i].p_type == PT_LOAD && ph[i].p_flags == (PF_R | PF_X)) rx = ph + i;
        if (ph[i].p_type == 0x60000042) reader = ph + i;
    }
    if (!rx || !reader) _exit(93);
    const char *name = getenv("TEST_INTERP");
    if (getenv("TEST_UNLINK") && unlink(name)) _exit(92);
    void *h = dlopen(name, RTLD_NOW | RTLD_NOLOAD);
    struct link_map *map = NULL;
    int registered = h && !dlinfo(h, RTLD_DI_LINKMAP, &map) && map->l_addr == getauxval(AT_BASE);
    uintptr_t address = bias + reader->p_vaddr;
    printf("p_filesz=%lu delta=%lu byte=%u registered=%d\n", (unsigned long)rx->p_filesz,
           (unsigned long)(address - (uintptr_t)&rx->p_filesz),
           *(const volatile unsigned char *)address, registered);
}
