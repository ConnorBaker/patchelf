#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 3) return 64;
    char *end;
    long position = strtol(argv[1], &end, 10);
    if (*end || position < 0) return 65;
    int fd = open("/proc/self/exe", O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) < 0) return 66;
    unsigned char *data = malloc(st.st_size);
    if (!data || pread(fd, data, st.st_size, 0) != st.st_size) return 67;
    size_t length = strlen(argv[2]);
    long found = -1;
    size_t copies = 0;
    for (off_t i = 0; i + length <= (size_t)st.st_size; ++i) {
        if (memcmp(data + i, argv[2], length) == 0) {
            found = i;
            ++copies;
        }
    }
    printf("%zu %ld\n", copies, found);
    free(data);
    close(fd);
    if (copies != 1) return 3;
    return found == position ? 0 : 2;
}
