#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>

static int writable(uintptr_t address) {
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) abort();
    char line[1024], permissions[5];
    unsigned long lo, hi;
    while (fgets(line, sizeof line, maps)) {
        if (sscanf(line, "%lx-%lx %4s", &lo, &hi, permissions) == 3 && lo <= address && address < hi) {
            fclose(maps);
            return permissions[1] == 'w';
        }
    }
    abort();
}

__attribute__((constructor))
static void observe(void) {
    const ElfW(Phdr) *ph = (const void *)getauxval(AT_PHDR);
    unsigned long count = getauxval(AT_PHNUM);
    const ElfW(Dyn) *dyn = NULL;
    for (unsigned long i = 0; i < count; ++i) {
        if (ph[i].p_type == PT_DYNAMIC) dyn = (const void *)ph[i].p_vaddr;
    }
    if (!dyn) abort();
    const ElfW(Dyn) *debug = NULL;
    const uintptr_t *init = NULL;
    for (const ElfW(Dyn) *it = dyn; it->d_tag != DT_NULL; ++it) {
        if (it->d_tag == DT_DEBUG) debug = it;
        if (it->d_tag == DT_INIT_ARRAY) init = (const void *)it->d_un.d_ptr;
    }
    const char *source_slot = getenv("ORIGINAL_DEBUG_SLOT");
    if (!debug || !init || !source_slot) abort();
    const char *source_init = getenv("ORIGINAL_INIT_SLOT");
    if (!source_init) abort();
    uintptr_t old_init = strtoul(source_init, NULL, 0);
    uintptr_t original = strtoul(source_slot, NULL, 0);
    int (*api)(void) = (int (*)(void))dlvsym(RTLD_DEFAULT, "exported_api", "MYAPP_1.0");
    if (!api) abort();
    fprintf(stderr, "page=%lu phdr=%" PRIuPTR " rows=%lu debug=%" PRIuPTR
            " live=%d old_live=%d same_debug=%d writable=%d old_writable=%d same_init=%d value=%d\n",
            getauxval(AT_PAGESZ), (uintptr_t)ph, count, (uintptr_t)&debug->d_un,
            debug->d_un.d_ptr != 0, *(volatile const uintptr_t *)original != 0,
            *(volatile const uintptr_t *)original == debug->d_un.d_ptr,
            writable((uintptr_t)&debug->d_un), writable(original), *(volatile const uintptr_t *)old_init == *init, api());
}
