#include <stdio.h>
#include <string.h>
int main(void) {
    FILE *maps = fopen("/proc/self/maps","r"); char line[1024],flags[5];
    if (!maps) return 2;
    while (fgets(line,sizeof line,maps))
        if (strstr(line,"[stack]") && sscanf(line,"%*s %4s",flags)==1)
            return puts(strchr(flags,'x') ? "X" : "-")<0;
    return 3;
}
