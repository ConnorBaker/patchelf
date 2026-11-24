#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <unistd.h>

const char resident_soname __asm__("libnewname.so.1") = 0;
const char resident_needed __asm__("libextra.so") = 0;

int read_original_dynamic(unsigned char *result, unsigned capacity) {
    Dl_info self;
    if (capacity < LENGTH || !dladdr(read_original_dynamic, &self))
        return -1;
    int fd = open(self.dli_fname, O_RDONLY);
    if (fd < 0) return -1;
    ssize_t size = pread(fd, result, LENGTH, OFFSET);
    close(fd);
    return size;
}

#ifdef LINK_PROVIDER
extern int extra_answer(void);
int call_version_provider(void) { return extra_answer(); }
#endif

#ifdef LINK_PROVIDER
#include <link.h>
int stored_pointer_adjusted(void) {
    Dl_info self;
    if (!dladdr(stored_pointer_adjusted, &self)) return -1;
    const ElfW(Dyn) *row = &_DYNAMIC[STRING_ROW];
    if (row->d_tag != DT_STRTAB) return -1;
    return row->d_un.d_ptr >= (ElfW(Addr))self.dli_fbase;
}
#endif

#ifdef OBSERVE_FIRST
long stored_first_operand(void) {
    return _DYNAMIC[0].d_tag == DT_NEEDED ? (long)_DYNAMIC[0].d_un.d_val : -1;
}
#endif
