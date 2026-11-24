#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <stdint.h>
#include <string.h>

extern Elf64_Dyn _DYNAMIC[];

unsigned long original_operand(void) {
    return ((volatile Elf64_Dyn *) _DYNAMIC)[SONAME_ORDINAL].d_un.d_val;
}

int original_mapped_name(void) {
    Dl_info own;
    return dladdr(original_mapped_name, &own) &&
        !memcmp((unsigned char *)own.dli_fbase + SONAME_VA, "libstable.so", 13);
}

/* The control enrols this local symbol at the compiled reader's word or its neighbor. */
__attribute__((used)) static unsigned char enrolled_soname_operand[8];
