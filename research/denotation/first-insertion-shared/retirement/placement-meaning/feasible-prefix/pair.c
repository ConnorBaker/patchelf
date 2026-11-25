#include <stdio.h>
extern const volatile unsigned char watched, second;
int exported_api(void) { return 42; }
int main(void) { printf("%d %u %u\n", exported_api(), watched, second); }
