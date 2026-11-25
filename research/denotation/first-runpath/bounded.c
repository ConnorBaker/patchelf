#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* A client that bounds its reads by STRSZ at the original link-time root. */
__attribute__((constructor)) static void observe_original_root(void) {
    const char *src = getenv("ORIGINAL_DYNAMIC_ROOT");
    if (!src) abort();
    const ElfW(Dyn) *row = (const void *)(uintptr_t)strtoull(src, NULL, 10);
    const char *strings = NULL;
    size_t size = 0, path = 0;
    int has_size = 0, has_path = 0;
    for (; row->d_tag != DT_NULL; ++row) {
        switch (row->d_tag) {
        case DT_STRTAB: strings = (const char *)row->d_un.d_ptr; break;
        case DT_STRSZ: size = row->d_un.d_val; has_size = 1; break;
        case DT_RUNPATH: path = row->d_un.d_val; has_path = 1; break;
        }
    }
    const char *value = "<absent>";
    if (has_path) {
        value = "<missing bound>";
        if (has_size && strings && path < size && memchr(strings+path, 0, size-path))
            value = strings+path;
    }
    fprintf(stderr, "bounded path [%s]\n", value);
}
