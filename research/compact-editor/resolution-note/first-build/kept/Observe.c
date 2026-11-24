#define main original_observer_main
#include "observe.c"
#undef main
#ifdef PACKAGE_PRELOAD
__attribute__((constructor)) static void main_notes(void) {
    struct check c = {"", 0, NULL};
    dl_iterate_phdr(observe, &c);
}
#else
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    struct check c = {argv[1], 0, NULL};
    if (!dl_iterate_phdr(observe, &c)) return 4;
    const char *(*z)(void) = dlsym(h, "zlibVersion");
    int (*pkg)(void) = dlsym(h, "package_status");
    if (z) printf("zlib %s\n", z());
    else if (pkg) printf("package %d\n", pkg());
    else return 5;
}
#endif
