__asm__(".pushsection .interp,\"a\"\n.asciz \"/old/ld\"\n.popsection");
extern int value(void);
int api(void) {return value();}
