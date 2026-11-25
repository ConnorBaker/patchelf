#include <stdio.h>
extern const volatile unsigned char watched;
int exported_api(void) { return 42; }
int main(int argc, char **argv) {
    unsigned value = watched;
    printf("%d %u\n", exported_api(), value);
    if (argc < 2) return 0;
    unsigned expected = 0;
    for (const char *p = argv[1]; *p; ++p) expected = expected*10 + (*p-'0');
    return value != expected;
}
