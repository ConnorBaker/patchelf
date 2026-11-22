#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *file = fopen("/proc/self/exe", "rb");
    if (file == NULL || fseek(file, strtol(argv[1], NULL, 10), SEEK_SET)) return 3;
    for (int i = 0; i < 700; ++i)
        if (fgetc(file) != ((i * 43 + i / 9 + 21) & 255)) return 1;
    puts("retained package record");
    return 0;
}
