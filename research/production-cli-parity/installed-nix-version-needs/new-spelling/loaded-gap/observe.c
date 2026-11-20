#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int observe_main(struct dl_phdr_info *image, size_t size, void *data)
{
    (void)size;
    if (image->dlpi_name[0] != '\0')
        return 0;
    uintptr_t file_offset = *(uintptr_t *)data;
    for (unsigned int i = 0; i < image->dlpi_phnum; ++i) {
        const ElfW(Phdr) *ph = &image->dlpi_phdr[i];
        if (ph->p_type == PT_LOAD && ph->p_flags == PF_R &&
            file_offset >= ph->p_offset && file_offset - ph->p_offset < ph->p_filesz) {
            uintptr_t va = image->dlpi_addr + ph->p_vaddr + (file_offset - ph->p_offset);
            fprintf(stderr, "main-loaded-byte=%u\n", (unsigned int)*(volatile unsigned char *)va);
            return 1;
        }
    }
    return 0;
}

__attribute__((constructor))
static void observe(void)
{
    const char *position = getenv("ELF_OBSERVED_FILE_OFFSET");
    if (position != NULL) {
        uintptr_t offset = strtoull(position, NULL, 10);
        dl_iterate_phdr(observe_main, &offset);
    }
}
