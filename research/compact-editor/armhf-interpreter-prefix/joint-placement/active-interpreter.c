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

extern const Elf64_Ehdr __ehdr_start;
extern int value(void);

int main(int argc, char **argv)
{
    if (argc != 3 || value() != 79) return 90;
    int fd = open("/proc/self/exe", O_RDONLY);
    Elf64_Ehdr header;
    if (fd < 0 || pread(fd, &header, sizeof header, 0) != sizeof header) return 91;

    for (size_t i = 0; i < header.e_phnum; ++i) {
        Elf64_Phdr row;
        off_t at = header.e_phoff + i * header.e_phentsize;
        if (pread(fd, &row, sizeof row, at) != sizeof row) return 92;
        if (row.p_type == PT_INTERP) {
            size_t fixed = strtoul(argv[2], NULL, 0);
            uint64_t old;
            memcpy(&old, (const char *)&__ehdr_start + fixed, sizeof old);
            intptr_t displacement = (intptr_t)getauxval(AT_PHDR) - (intptr_t)&__ehdr_start;
            printf("old=%lu active=%lu phoff=%lu aux-relative=%ld provider=%d\n",
                    old, row.p_filesz, header.e_phoff, displacement, value());
            return strcmp(argv[1], "active") == 0 ? row.p_filesz != 27 : old != 27;
        }
    }
    return 93;
}
