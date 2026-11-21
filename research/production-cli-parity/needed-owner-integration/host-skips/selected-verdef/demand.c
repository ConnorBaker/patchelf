#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdlib.h>
#include <unistd.h>

__attribute__((constructor)) static void check_version(void) {
    const char *wanted = getenv("DEMAND_VERSION");
    if (!wanted) _exit(90);
    dlerror();
    int (*api)(void) = (int (*)(void))dlvsym(RTLD_DEFAULT, "exported_api", wanted);
    if (dlerror() != NULL || !api) _exit(91);
    if (api() != atoi(getenv("DEMAND_RETURN"))) _exit(92);
}
