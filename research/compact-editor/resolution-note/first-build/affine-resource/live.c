#define main section_owner_main
#include "../../section-owners/observe.c"
#undef main

int main(int argc, char **argv) {
    if (argc < 2 || argc % 2) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    struct check c = {argv[1], argc-2, argv+2};
    if (!dl_iterate_phdr(observe, &c)) return 4;
    const char *(*version)(void) = dlsym(lib, "zlibVersion");
    if (!version) return 5;
    puts(version());
}
