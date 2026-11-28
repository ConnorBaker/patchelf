#define main package_main
#include "main.c"
#undef main
#include <link.h>
#include <sys/auxv.h>
#include <unistd.h>

const char duplicate[] = ORIGINAL_INTERPRETER;
extern const volatile unsigned char original_slack;

int main(int argc, char **argv) {
    if (argc != 4 || package_main() || unlink(argv[3])) return 1;
    for (int i = 1; i <= 2; ++i) {
        struct link_map *map = 0;
        void *handle = dlopen(argv[i], RTLD_NOW | RTLD_NOLOAD);
        printf("%d ", handle && !dlinfo(handle, RTLD_DI_LINKMAP, &map) &&
                     map->l_addr == getauxval(AT_BASE));
    }
    const ElfW(Phdr) *ph = (const void *)getauxval(AT_PHDR);
    for (unsigned long i = 0; i < getauxval(AT_PHNUM); ++i)
        if (ph[i].p_type == PT_INTERP) {
            printf("%u %lu\n", original_slack, (unsigned long)ph[i].p_filesz);
            return 0;
        }
    return 1;
}
