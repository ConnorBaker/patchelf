#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *image = dlopen(argv[1], RTLD_NOW);
    if (!image) return 21;
    const char *(*version)(void) = dlsym(image, "zlibVersion");
    if (!version) return 22;
    puts(version());
    return dlopen(argv[2], RTLD_NOW | RTLD_NOLOAD) == image ? 0 : 23;
}
