#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void read_exported_version(void) {
    int (*exported)(void) = (int (*)(void))dlvsym(RTLD_DEFAULT, "exported_api", "MYAPP_1.0");
    if (!exported || dlvsym(RTLD_DEFAULT, "exported_api", "MYAPP_2.0"))
        exit(2);
    fprintf(stderr, "exported_api@MYAPP_1.0=%d\n", exported());
}
