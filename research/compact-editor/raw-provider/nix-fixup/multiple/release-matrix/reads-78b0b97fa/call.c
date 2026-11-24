#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#ifndef COMPRESS
#define COMPRESS compress2
#endif
extern int COMPRESS(unsigned char *, unsigned long *, const unsigned char *, unsigned long, int);
extern int uncompress(unsigned char *, unsigned long *, const unsigned char *, unsigned long);
extern const char *zlibVersion(void);

int main(void) {
    unsigned char plain[65792], packed[66048], back[65792];
    unsigned long size = sizeof packed, restored = sizeof back;
    Dl_info info;
    for (size_t i = 0; i < sizeof plain; i++) plain[i] = (unsigned char)i;
    if (COMPRESS(packed, &size, plain, sizeof plain, 9) ||
        uncompress(back, &restored, packed, size) ||
        restored != sizeof plain || memcmp(back, plain, restored)) return 1;
    if (!dladdr((void *)COMPRESS, &info)) return 2;
    printf("%s\n%s\n", info.dli_fname, zlibVersion());
    return fwrite(packed, 1, size, stdout) != size;
}
