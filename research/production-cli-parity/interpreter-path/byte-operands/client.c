#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
int main(void) {
    FILE *maps = fopen("/proc/self/maps", "r");
    char *s = NULL; size_t cap = 0; unsigned long lo, hi, base = getauxval(AT_BASE);
    if (!maps) return 2;
    while (getline(&s, &cap, maps) > 0) {
        if (sscanf(s,"%lx-%lx",&lo,&hi) == 2 && lo <= base && base < hi) {
            char *p = s; while (*p && *p != '/') ++p;
            fputs(p,stdout);
            return *p != '/' ? 3 : 0;
        }
    }
    return 4;
}
