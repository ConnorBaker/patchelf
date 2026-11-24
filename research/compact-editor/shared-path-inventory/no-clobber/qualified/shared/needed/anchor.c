#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <unistd.h>

extern int pkg_value(void);

int main(void) {
    int self = open("/proc/self/exe", O_RDONLY);
    unsigned index;
    if (self < 0 || pread(self, &index, sizeof index, VERSION_OPERAND) != sizeof index)
        return 91;
    close(self);
    printf("needed");
    for (const ElfW(Dyn) *r = _DYNAMIC; r->d_tag != DT_NULL; ++r)
        if (r->d_tag == DT_NEEDED)
            printf(" %lu", (unsigned long)r->d_un.d_val);
    printf(" version %u provider %d\n", index, pkg_value());
    return 0;
}
