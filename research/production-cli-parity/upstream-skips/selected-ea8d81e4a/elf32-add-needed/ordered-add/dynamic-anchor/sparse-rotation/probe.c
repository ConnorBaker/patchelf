typedef unsigned U;
typedef struct { U tag,value; } Dyn;
typedef struct { U type,offset,vaddr,paddr,filesz,memsz,flags,align; } Phdr;
extern U getauxval(U);
extern int printf(const char *,...);
static const Dyn *entry(const Dyn *d,U tag) {
    while (d->tag && d->tag!=tag) ++d;
    return d->tag==tag?d:0;
}
__attribute__((constructor)) static void inspect(void) {
    const Dyn *anchor=(const Dyn *)ORIGINAL_VA;
    const Phdr *p=(const Phdr *)getauxval(3);
    for(U i=0;i<getauxval(5);++i) if(p[i].type==2) {
        const Dyn *a=(const Dyn *)p[i].vaddr;
        const Dyn *r=entry(a,19), *old=entry(anchor,19), *dbg=entry(a,21), *ad=entry(anchor,21);
        printf("RELENT active=%u anchor=%u DEBUG-VA=%x live=%u same-slot=%u both-hashes=%u\n",
          r?r->value:0, old?old->value:0, (U)&dbg->value, dbg->value!=0, dbg==ad,
          entry(a,4)!=0 && entry(a,0x6ffffef5)!=0 && entry(anchor,4)!=0 && entry(anchor,0x6ffffef5)!=0);
        return;
    }
}
