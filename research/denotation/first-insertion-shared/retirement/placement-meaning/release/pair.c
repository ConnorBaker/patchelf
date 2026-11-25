#include <stdint.h>
#include <stdio.h>

extern const volatile uint64_t watched;
extern const volatile unsigned char second;

int exported_api(void) { return 42; }

int main(void) {
    printf("%d %llu %u\n", exported_api(), (unsigned long long)watched, second);
}
