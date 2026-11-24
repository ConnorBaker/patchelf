extern long write(int, const void *, unsigned long);
__attribute__((constructor)) static void observe(void) {
    const volatile unsigned *slot = (void *)0x41084c;
    if (*slot) {
        const volatile char *path = (const volatile char *)(unsigned long)*slot;
        char msg[] = "GOT interpreter leaf=0\n";
        msg[sizeof(msg)-3] = path[11];
        write(1, msg, sizeof(msg)-1);
    }
}
