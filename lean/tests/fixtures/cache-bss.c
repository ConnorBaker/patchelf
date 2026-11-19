#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>

#ifdef CACHE_PROBE_LIBRARY

static int check_headers(struct dl_phdr_info *image, size_t size, void *unused)
{
    if (*image->dlpi_name) return 0;
    Elf64_Ehdr header;
    int fd = open("/proc/self/exe", O_RDONLY);
    if (fd < 0 || read(fd, &header, sizeof(header)) != sizeof(header)) return -1;
    size_t len = header.e_phnum * sizeof(Elf64_Phdr);
    Elf64_Phdr *disk = malloc(len);
    uintptr_t aux = getauxval(AT_PHDR);
    int ok = disk && pread(fd, disk, len, header.e_phoff) == len &&
        aux == (uintptr_t)image->dlpi_phdr &&
        getauxval(AT_PHNUM) == header.e_phnum && !memcmp(disk, (void *)aux, len);
    int identifies_owner = 0;
    for (size_t i = 0; ok && i < header.e_phnum; ++i) {
        Elf64_Phdr *p = &disk[i];
        if (p->p_type == PT_LOAD && p->p_offset <= header.e_phoff &&
            header.e_phoff + len <= p->p_offset + p->p_filesz &&
            aux == image->dlpi_addr + p->p_vaddr + (header.e_phoff - p->p_offset))
            identifies_owner = 1;
    }
    ok = ok && identifies_owner;
    free(disk);
    close(fd);
    return ok ? 1 : -1;
}

int cached_dependency(void)
{
    return dl_iterate_phdr(check_headers, NULL) == 1 ? 42 : 0;
}
#else
static volatile unsigned char buffer[16 * 1024 * 1024];
extern int cached_dependency(void);

int main(void)
{
    for (size_t i = 0; i < sizeof(buffer); ++i) if (buffer[i]) return 2;
    buffer[sizeof(buffer) - 1] = 1;
    return cached_dependency() == 42 ? 0 : 3;
}
#endif
