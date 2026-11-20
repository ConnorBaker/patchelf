#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int observe(struct dl_phdr_info *obj, size_t size, void *context) {
    (void) size;
    (void) context;
    if (obj->dlpi_name && *obj->dlpi_name) return 0;
    const char *roles[] = {"SYMBOL_VALUE", "DECLARED_NOTE"};
    for (size_t r = 0; r < 2; ++r) {
        const char *arg = getenv(roles[r]);
        if (!arg) return 1;
        uintptr_t at = strtoull(arg, NULL, 0);
        for (size_t i = 0; i < obj->dlpi_phnum; ++i) {
            const ElfW(Phdr) *p = &obj->dlpi_phdr[i];
            if (p->p_type != PT_LOAD || !(p->p_flags & PF_R) || at < p->p_vaddr ||
                p->p_filesz < 32 || at - p->p_vaddr > p->p_filesz - 32) continue;
            const unsigned char *bytes = (const unsigned char *)(obj->dlpi_addr + at);
            fprintf(stderr, "%s=", roles[r]);
            for (size_t j = 0; j < 32; ++j) fprintf(stderr, "%02x", bytes[j]);
            fputc('\n', stderr);
            break;
        }
    }
    return 1;
}

__attribute__((constructor)) static void probe(void) {
    dl_iterate_phdr(observe, NULL);
}
