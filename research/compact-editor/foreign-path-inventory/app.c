__asm__(".pushsection .interp,\"a\",%progbits\n.hidden pkgpath\npkgpath: .asciz \"/pkg-A/ld.so\"\n.popsection");
extern const unsigned char pkgpath[] __attribute__((visibility("hidden")));
static const unsigned char *volatile stored = pkgpath + INDEX;
int package_byte(void) { return *stored; }
