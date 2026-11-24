#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <string.h>
#include <unistd.h>

#if defined(REGISTER_IN_ELF) && defined(CHECK_FIRST_NEEDED)
unsigned char retained_first[13];
#endif

#if defined(REGISTER_IN_ELF) && !defined(CHECK_FIRST_NEEDED)
#define OWNER ".globl retained_interp_a\n.type retained_interp_a, %object\nretained_interp_a:\n.size retained_interp_a,8\n"
#else
#define OWNER ""
#endif
__asm__(".pushsection .interp,\"a\"\n" OWNER ".asciz \"/old/ld\"\n.popsection");

int read_package_anchors(unsigned char *b) {
    Dl_info own;
    if (!dladdr(read_package_anchors, &own)) return 0;
    int fd = open(own.dli_fname, O_RDONLY);
    if (fd < 0) return 0;
    int ok = pread(fd, b, 13, SONAME_OFFSET) == 13 &&
             pread(fd, b + 13, 12, PATH_OFFSET) == 12 &&
             pread(fd, b + 25, 8, INTERP_OFFSET) == 8;
    return close(fd) == 0 && ok;
}

int package_status(void) {
    unsigned char b[33];
#ifdef CHECK_FIRST_NEEDED
    unsigned char entry[13] = { 1, 0, 0, 0, 0, 0, 0, 0, NEEDED_INDEX };
    return read_package_anchors(b) && !memcmp(b, entry, 13);
#else
    return read_package_anchors(b) && !memcmp(b, "libstable.so", 13) &&
           !memcmp(b + 25, "/old/ld", 8);
#endif
}
