#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <unistd.h>
int a_symbol_name;
extern int supplied(void);
int foo(void) { return a_symbol_name + supplied(); }
extern const unsigned char __ehdr_start[];
const void *old_string(void) { return __ehdr_start + OLD_OFFSET; }
const void *current_string(void) {
    for (const ElfW(Dyn) *p = _DYNAMIC; p->d_tag != DT_NULL; ++p)
        if (p->d_tag == DT_STRTAB) return (const unsigned char *)p->d_un.d_ptr + OLD_INDEX;
    return 0;
}
int old_file(unsigned char out[14]) {
    Dl_info self;
    if (!dladdr(old_file,&self)) return -1;
    int fd = open(self.dli_fname,O_RDONLY);
    if (fd<0) return -1;
    int n = pread(fd,out,14,OLD_OFFSET);
    close(fd);
    return n;
}
