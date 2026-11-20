int alpha(void) { return 17; }
int beta(void) { return 29; }
int v1(void) { return 41; }
int v2(void) { return 42; }
__asm__(".symver v1,dual@V1");
__asm__(".symver v2,dual@@V2");
