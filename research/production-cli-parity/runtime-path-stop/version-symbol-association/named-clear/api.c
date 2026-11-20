int a1(void){return 35;} int a2(void){return 88;}
int b1(void){return 73;} int b2(void){return 99;}
__asm__(".symver a1,api@VERS_1"); __asm__(".symver a2,api@@VERS_2");
__asm__(".symver b1,anchor@VERS_1"); __asm__(".symver b2,anchor@@VERS_2");
