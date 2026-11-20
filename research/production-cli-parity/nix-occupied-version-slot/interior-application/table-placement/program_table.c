#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>

static int table(struct dl_phdr_info *image, size_t size, void *unused) {
    (void)size;
    (void)unused;
    if (image->dlpi_name[0]) return 0;
    int fd = open("/proc/self/exe", O_RDONLY);
    Elf64_Ehdr eh;
    if (fd < 0 || pread(fd, &eh, sizeof(eh), 0) != sizeof(eh)) _exit(91);
    size_t length = eh.e_phnum * eh.e_phentsize;
    void *bytes = malloc(length);
    if (!bytes || pread(fd, bytes, length, eh.e_phoff) != (ssize_t)length) _exit(92);
    const void *aux = (const void *)getauxval(AT_PHDR);
    if (getauxval(AT_PHNUM) != eh.e_phnum || getauxval(AT_PHENT) != eh.e_phentsize ||
        aux != image->dlpi_phdr || memcmp(bytes, aux, length)) _exit(93);
    fprintf(stderr, "file=%lu mapped=%lu length=%zu\n", (unsigned long)eh.e_phoff,
            (unsigned long)((uintptr_t)aux - image->dlpi_addr), length);
    free(bytes);
    close(fd);
    return 1;
}

__attribute__((constructor)) static void inspect(void) {
    if (!dl_iterate_phdr(table, NULL)) _exit(94);
}
