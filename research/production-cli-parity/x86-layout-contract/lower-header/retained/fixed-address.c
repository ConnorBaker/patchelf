#include <signal.h>
#include <setjmp.h>
#include <stdio.h>
static sigjmp_buf recovery;
static void fault(int which) { siglongjmp(recovery, 1); }
int main(void) {
    signal(SIGSEGV, fault);
    if (sigsetjmp(recovery, 1)) { puts("unmapped"); return 0; }
    printf("mapped first byte %u\n", *(volatile unsigned char *)0x3ff000);
    return 0;
}
