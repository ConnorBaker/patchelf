#include <stddef.h>
extern const char *zlibVersion(void);

static volatile unsigned char bss[16 * 1024 * 1024];

const char *request_version(void)
{
    for (size_t i = 0; i < sizeof bss; ++i)
        if (bss[i] != 0) return "unexpected initial BSS";
    bss[sizeof bss - 1] = 1;
    return zlibVersion();
}
