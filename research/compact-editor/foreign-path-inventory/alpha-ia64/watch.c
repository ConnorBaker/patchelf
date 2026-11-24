extern long write(int, const void *, unsigned long);

__attribute__((constructor)) static void observe(void) {
    volatile unsigned long *got = (void *)0x120020000UL;
    volatile unsigned long *debug = (void *)0x12001fee8UL;
    char line[] = "hooks=00 puts=0 debug=0\n";
    line[6] += got[0] != 0;
    line[7] += got[1] != 0;
    line[14] += got[3] == 0x120000408UL;
    line[22] += *debug > 4096;
    write(1, line, sizeof(line) - 1);
}
