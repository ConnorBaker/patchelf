#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>

/* Read the slots through the active DYNAMIC and through their original VAs. */
__attribute__((constructor)) static void arrays(void) {
    const ElfW(Phdr) *ph = (const void *)getauxval(AT_PHDR);
    const ElfW(Dyn) *dynamic = NULL;
    for (unsigned i = 0; i < getauxval(AT_PHNUM); ++i)
        if (ph[i].p_type == PT_DYNAMIC) dynamic = (const void *)ph[i].p_vaddr;
    if (!dynamic) abort();
    const unsigned long *init = NULL, *fini = NULL;
    for (const ElfW(Dyn) *d = dynamic; d->d_tag != DT_NULL; ++d) {
        if (d->d_tag == DT_INIT_ARRAY) init = (const void *)d->d_un.d_ptr;
        if (d->d_tag == DT_FINI_ARRAY) fini = (const void *)d->d_un.d_ptr;
    }
    const char *si = getenv("ORIGINAL_INIT_SLOT"), *sf = getenv("ORIGINAL_FINI_SLOT");
    if (!init || !fini || !si || !sf) abort();
    const volatile unsigned long *original_init = (const void *)strtoul(si, NULL, 0);
    const volatile unsigned long *original_fini = (const void *)strtoul(sf, NULL, 0);
    fprintf(stderr, "active_init=%lu active_fini=%lu fixed_init=%lu fixed_fini=%lu\n",
            *init, *fini, *original_init, *original_fini);
}
