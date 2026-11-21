typedef unsigned U;
typedef struct { U tag, arg; } Dyn;
typedef struct { U type,off,vaddr,paddr,filesz,memsz,flags,align; } Phdr;
extern const Dyn _DYNAMIC[];
extern U getauxval(U);
extern int printf(const char *, ...);
static void show(const char *source, const Dyn *d) {
    const char *pool = 0;
    for (const Dyn *p = d; p->tag; ++p)
        if (p->tag == 5) pool = (const char *)p->arg;
    printf("%s", source);
    for (const Dyn *p = d; p->tag; ++p)
        if (p->tag == 1) printf(" %s", pool+p->arg);
    printf("\n");
}
int main(void) {
    const Phdr *p = (const Phdr *)getauxval(3);
    for (U i=0; i<getauxval(5); ++i)
        if (p[i].type == 2) {
            show("_DYNAMIC", _DYNAMIC);
            show("PT_DYNAMIC", (const Dyn *)p[i].vaddr);
            return 0;
        }
    return 1;
}
char buf[16*1024*1024];
