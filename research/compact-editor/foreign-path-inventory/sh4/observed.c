extern long write(int, const void *, unsigned long);
__attribute__((constructor)) static void observe(void) {
    volatile unsigned *got = (void *)0x4106f8;
    volatile unsigned *debug = (void *)0x410644;
    char s[] = "hooks=00 puts=0 debug=0\n";
    s[6] += got[1] != 0;
    s[7] += got[2] != 0;
    s[14] += got[3] == 0x400348;
    s[22] += *debug > 4096;
    write(1, s, sizeof(s)-1);
}
