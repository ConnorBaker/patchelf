#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor)) static void lookup_versions(void)
{
    const char *names[] = {"exported_api", getenv("RENAMED_EXPORT")};
    const char *versions[] = {"MYAPP_1.0", "MYAPP_2.0"};
    for (unsigned n = 0; n < 2; ++n) {
        for (unsigned v = 0; v < 2; ++v) {
            int (*fn)(void) = (int (*)(void))dlvsym(RTLD_DEFAULT, names[n], versions[v]);
            printf("%s@%s=%d\n", names[n], versions[v], fn ? fn() : -1);
        }
    }
}
