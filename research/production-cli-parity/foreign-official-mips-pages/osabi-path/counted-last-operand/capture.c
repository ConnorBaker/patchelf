#include "posix.c"
#include <stdio.h>
#include <stdlib.h>
/* The VM runs inside lean. Supply the script's raw process argv to the production FFI. */
__attribute__((constructor)) static void vm_args(void) {
    FILE *f = fopen("/proc/self/cmdline", "rb");
    if (!f) abort();
    char *arg = NULL;
    size_t cap = 0;
    while (getdelim(&arg, &cap, 0, f) >= 0) {
        if (process_argc || strstr(arg, "Public.lean")) {
            process_argv = realloc(process_argv, (process_argc + 1) * sizeof(*process_argv));
            process_argv[process_argc++] = strdup(arg);
        }
    }
    free(arg); fclose(f);
}
#include "boxed.c"
