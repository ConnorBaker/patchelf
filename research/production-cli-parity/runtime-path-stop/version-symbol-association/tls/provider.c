__thread int first = 35;
__thread int second = 88;
__asm__(".symver first,api@VERS_1");
__asm__(".symver second,api@@VERS_2");
int anchor(void) { return 99; }
