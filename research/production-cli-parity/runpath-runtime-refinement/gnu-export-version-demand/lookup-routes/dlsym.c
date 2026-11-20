extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
int main(int argc, char **argv) {
    if (argc != 3) return 90;
    void *dso = dlopen(argv[1], 2);
    if (!dso) return 91;
    int (*fn)(void) = dlsym(dso, argv[2]);
    return fn ? fn() : 92;
}
