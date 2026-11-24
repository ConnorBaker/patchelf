#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
unsigned char declared_read[8];
uint64_t observed(void) {
    Dl_info own;
    if (!dladdr(observed, &own)) return UINT64_MAX;
    uint64_t value;
    __builtin_memcpy(&value, (char *) own.dli_fbase + WATCH, sizeof(value));
    return value;
}
