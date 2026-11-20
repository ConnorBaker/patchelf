int alternate_v1(void) { return 71; }
int alternate_v2(void) { return 88; }
int anchor(void) { return 99; }
__asm__(".symver alternate_v1,api@VERS_1");
__asm__(".symver alternate_v2,api@@VERS_2");
