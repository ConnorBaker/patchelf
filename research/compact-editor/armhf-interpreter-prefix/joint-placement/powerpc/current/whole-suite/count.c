extern unsigned long getauxval(unsigned long);
extern void _exit(int);
__attribute__((constructor)) static void check_count(void) {
    if (getauxval(5) == 10) _exit(10);
}
