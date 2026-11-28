#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>

static int same_directory(void) {
    int fd = open("/proc/self/exe", O_RDONLY);
    Elf64_Ehdr h;
    if (fd < 0 || read(fd, &h, sizeof h) != sizeof h) return 0;
    size_t size = h.e_phnum * h.e_phentsize;
    char *buf = malloc(size);
    int agrees = buf && pread(fd, buf, size, h.e_phoff) == (ssize_t)size
        && getauxval(AT_PHNUM) == h.e_phnum && getauxval(AT_PHENT) == h.e_phentsize
        && !memcmp((void *)getauxval(AT_PHDR), buf, size);
    free(buf);
    close(fd);
    return agrees;
}

int main(int argc, char **argv) {
    if (argc != 4 || unlink(argv[2]) || !same_directory()) return 2;
    unsigned char *alias = (void *)strtoull(argv[3], NULL, 0);
    printf("original alias %c\n", *(volatile unsigned char *)alias);
    for (int i = 1; i <= 2; ++i) {
        void *handle = dlopen(argv[i], RTLD_NOW | RTLD_NOLOAD);
        if (!handle) {
            puts("absent");
            continue;
        }
        struct link_map *map;
        if (dlinfo(handle, RTLD_DI_LINKMAP, &map) || map->l_addr != getauxval(AT_BASE))
            return 3;
        puts("loader");
        dlclose(handle);
    }
}
