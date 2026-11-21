#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 3 || unlink(argv[2]) != 0)
        return 2;
    for (int i = 1; i <= 2; ++i) {
        void *handle = dlopen(argv[i], RTLD_NOW | RTLD_NOLOAD);
        printf("%s\n", handle ? "loaded" : "absent");
        if (handle)
            dlclose(handle);
    }
    return 0;
}
