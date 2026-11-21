#include <stdio.h>
int old_api(void) {return 41;}
int current_api(void) {return 42;}
__asm__(".symver old_api,exported_api@MYAPP_1.0");
__asm__(".symver current_api,exported_api@@MYAPP_2.0");
int main(void) {printf("%d", current_api());return 0;}
