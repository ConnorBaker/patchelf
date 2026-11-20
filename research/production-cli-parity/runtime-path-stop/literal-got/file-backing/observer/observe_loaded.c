#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <inttypes.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!handle) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    struct link_map *map;
    const ElfW(Phdr) *headers;
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map) < 0) return 1;
    int count = dlinfo(handle, RTLD_DI_PHDR, &headers);
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0) return 1;
    unsigned int found = 0;
    for (int i = 0; i < count; ++i) {
        const ElfW(Phdr) *p = &headers[i];
        if (p->p_type != 0x60000042) continue;
        unsigned char file;
        if (p->p_filesz != 1 || pread(fd, &file, 1, p->p_offset) != 1) return 1;
        const unsigned char *mem = (void *)(map->l_addr + p->p_vaddr);
        printf("%s\t%" PRIu64 "\t%" PRIu64 "\t%u\t%u\n", argv[1], (uint64_t)p->p_offset, (uint64_t)p->p_vaddr, file, *mem);
        ++found;
    }
    close(fd);
    dlclose(handle);
    return found == 1 ? 0 : 1;
}
