static char seed[] = "seed";
char *volatile ptr = seed;
void _start(void) {
    char *p = ptr;
    unsigned n = 0;
    while (p[n]) ++n;
    __asm__ volatile("int $0x80" : : "a"(4), "b"(1), "c"(p), "d"(n) : "memory");
    __asm__ volatile("int $0x80" : : "a"(1), "b"(n) : "memory");
    __builtin_unreachable();
}
