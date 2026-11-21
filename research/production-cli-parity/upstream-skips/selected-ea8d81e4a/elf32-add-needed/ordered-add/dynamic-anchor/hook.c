extern int printf(const char *, ...);
void __gmon_start__(void) {}
__attribute__((constructor)) static void inspect(void) {
    extern void __gmon_start__(void);
    void (*const volatile *got)(void)=(void (*const volatile *)(void))TARGET_GOT;
    printf("original GLOB_DAT slot resolves hook: %d\n", *got == __gmon_start__);
}
