int first(void) { return 35; }
int second(void) { return 88; }
__asm__(".symver first,api@VERS_1");
__asm__(".symver second,api@@VERS_2");
int anchor(void) { return 99; }
