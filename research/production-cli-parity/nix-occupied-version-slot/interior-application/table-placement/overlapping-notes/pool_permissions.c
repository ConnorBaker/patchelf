#define _GNU_SOURCE
#include <inttypes.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>

/* Fixture observer. The original .bss occupies eight bytes at VA 0x20010. */
static int main_image(struct dl_phdr_info *image, size_t size, void *arg) {
    (void)size;
    (void)arg;
    if ((uintptr_t)image->dlpi_phdr != getauxval(AT_PHDR)) return 0;
    uintptr_t base = image->dlpi_addr;
    uintptr_t pool = 0;
    for (size_t i = 0; i < image->dlpi_phnum; ++i) {
        const ElfW(Phdr) *ph = &image->dlpi_phdr[i];
        if (ph->p_type != PT_DYNAMIC) continue;
        const ElfW(Dyn) *dyn = (const ElfW(Dyn) *)(base + ph->p_vaddr);
        for (size_t j = 0; j < ph->p_memsz / sizeof(*dyn) && dyn[j].d_tag != DT_NULL; ++j)
            if (dyn[j].d_tag == DT_STRTAB) pool = dyn[j].d_un.d_ptr;
    }
    if (pool && pool < base) pool += base;
    FILE *maps = fopen("/proc/self/maps", "r");
    char line[1024], permissions[5] = "?";
    if (maps) {
        while (fgets(line, sizeof(line), maps)) {
            uintptr_t lo, hi;
            char flags[5];
            if (sscanf(line, "%" SCNxPTR "-%" SCNxPTR " %4s", &lo, &hi, flags) == 3 &&
                lo <= pool && pool < hi) {
                strcpy(permissions, flags);
                break;
            }
        }
        fclose(maps);
    }
    unsigned char *bss = (unsigned char *)(base + 0x20010);
    fprintf(stderr, "dynstr=%" PRIxPTR " maps=%s old_bss=", pool - base, permissions);
    for (size_t i = 0; i < 8; ++i) fprintf(stderr, "%02x", bss[i]);
    fputc('\n', stderr);
    return 1;
}
__attribute__((constructor)) static void observe(void) {
    dl_iterate_phdr(main_image, NULL);
}
