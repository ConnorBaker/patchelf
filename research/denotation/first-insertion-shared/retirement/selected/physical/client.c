#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>

extern int provider(void);
static volatile int anchor = 19;

int main(int argc, char **argv) {
    const Elf64_Phdr *table = (const Elf64_Phdr *)getauxval(AT_PHDR);
    const uintptr_t address = (uintptr_t)&anchor;
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i) {
        const Elf64_Phdr *p = table + i;
        if (p->p_type != PT_LOAD || address < p->p_vaddr || address - p->p_vaddr >= p->p_memsz)
            continue;
        const int value = provider();
        printf("%zu %lu %lu %d\n", i, p->p_vaddr, p->p_paddr, value);
        if (value != 73 || argc != 3) return 3;
        const uint64_t expected = strtoull(argv[2], NULL, 0);
        if (!strcmp(argv[1], "raw")) return expected != p->p_paddr;
        if (!strcmp(argv[1], "delta")) return expected != p->p_paddr - p->p_vaddr;
        return 4;
    }
    return 5;
}
