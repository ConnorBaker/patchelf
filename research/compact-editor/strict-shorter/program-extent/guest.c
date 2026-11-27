#include <elf.h>
#include <stdio.h>
#include <sys/auxv.h>

int main(void) {
    const Elf64_Phdr *headers = (void *)getauxval(AT_PHDR);
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i) {
        if (headers[i].p_type == PT_INTERP) {
            printf("%lu\n", (unsigned long)headers[i].p_filesz);
            return 0;
        }
    }
    return 1;
}
