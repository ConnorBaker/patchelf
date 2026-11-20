#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *mod = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!mod) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    int (*parse)(const char*, uint8_t*) = dlsym(mod, "str2ba");
    int (*print)(const uint8_t*, char*) = dlsym(mod, "ba2str");
    const char *address = "01:23:45:67:89:AB";
    uint8_t bytes[6];
    char out[18];
    if (!parse || !print || parse(address, bytes) || print(bytes, out) != 17) return 3;
    puts(out);
    return strcmp(out, address) != 0;
}
