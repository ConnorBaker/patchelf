#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int notes(struct dl_phdr_info *image, size_t size, void *arg) {
    if (*image->dlpi_name) return 0;
    for (size_t i = 0; i < image->dlpi_phnum; ++i) {
        const ElfW(Phdr) *p = &image->dlpi_phdr[i];
        if (p->p_type != PT_NOTE) continue;
        size_t align = p->p_align < 4 ? 4 : p->p_align;
        const unsigned char *start = (const unsigned char *)(image->dlpi_addr + p->p_vaddr);
        for (size_t at = 0; at + sizeof(ElfW(Nhdr)) <= p->p_memsz;) {
            ElfW(Nhdr) n;
            memcpy(&n, start + at, sizeof n);
            size_t desc = at + ((sizeof n + n.n_namesz + align - 1) & ~(align - 1));
            if (desc > p->p_memsz || n.n_descsz > p->p_memsz - desc) break;
            if (n.n_namesz == 4 && !memcmp(start + at + sizeof n, "GNU", 4)) {
                fprintf(stderr,"GNU %u ",n.n_type);
                for (size_t j = 0; j < n.n_descsz; ++j) fprintf(stderr,"%02x",start[desc+j]);
                fputc('\n',stderr);
            }
            at += ((desc - at + n.n_descsz + align - 1) & ~(align - 1));
        }
    }
    return 1;
}

__attribute__((constructor)) static void inspect(void) {
    dl_iterate_phdr(notes, NULL);
}
