#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

#ifndef LIBZ_HANDLE_VA
#define LIBZ_HANDLE_VA 0x30098
#endif
#ifndef LIBZ_GUARD_VA
#define LIBZ_GUARD_VA 0x300a0
#endif

extern int __cxa_atexit(void (*)(void *), void *, void *);

static void record_unload(void *counter)
{
    ++*(int *)counter;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!library) {
        fprintf(stderr, "%s\n", dlerror());
        return 2;
    }
    struct link_map *map;
    if (dlinfo(library, RTLD_DI_LINKMAP, &map)) return 3;
    const char *(*version)(void) = dlsym(library, "zlibVersion");
    unsigned long (*crc)(unsigned long, const unsigned char *, unsigned) =
        dlsym(library, "crc32");
    if (!version || !crc) return 4;

    /* The caller verifies this exact GNU-ld .fini_array and relocated handle. */
    void **slot = (void **)(map->l_addr + LIBZ_HANDLE_VA);
    if (*slot != (void *)slot) return 5;
    static int called;
    if (__cxa_atexit(record_unload, &called, *slot)) return 6;
    const unsigned char *guard = (const unsigned char *)(map->l_addr + LIBZ_GUARD_VA);
    printf("%s %08lx ", version(), crc(0, (const unsigned char *)"123456789", 9));
    for (size_t i = 0; i < 8; ++i) printf("%02x", guard[i]);
    if (dlclose(library)) return 7;
    printf(" %d\n", called);
    if (fflush(stdout)) return 8;
    _exit(0);
}
