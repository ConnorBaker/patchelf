#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor)) static void read_startup_byte(void) {
    uintptr_t address = strtoull(getenv("ELF_OBSERVED_BYTE"), NULL, 0);
    fprintf(stderr, "%u\n", (unsigned)*(volatile const unsigned char *)address);
}
