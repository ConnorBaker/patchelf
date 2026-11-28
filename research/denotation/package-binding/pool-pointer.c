#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <unistd.h>
#include <string.h>
__attribute__((constructor)) static void probe(void) {
    const ElfW(Phdr) *ph=(void*) getauxval(AT_PHDR);
    uintptr_t base=0; const ElfW(Phdr) *dyn=NULL;
    for (unsigned i=0; i<getauxval(AT_PHNUM); ++i) {
        if (ph[i].p_type==PT_PHDR) base=(uintptr_t)ph-ph[i].p_vaddr;
        if (ph[i].p_type==PT_DYNAMIC) dyn=ph+i;
    }
    if (!dyn) _exit(78);
    const ElfW(Dyn) *rs=(void*)(base+dyn->p_vaddr), *st=NULL;
    size_t name=0;
    for (size_t i=0; i<dyn->p_filesz/sizeof(*rs) && rs[i].d_tag!=DT_NULL; ++i) {
        if (rs[i].d_tag==DT_STRTAB) st=rs+i;
        if (rs[i].d_tag==DT_NEEDED && !name) name=rs[i].d_un.d_val;
    }
    if (!st || !name) _exit(79);
    uintptr_t value=st->d_un.d_ptr, field=(uintptr_t)&st->d_un.d_ptr-base;
    uintptr_t watched=strtoul(getenv("WATCH_VA"),NULL,0);
    const char *s=(const char*)value+name;
    if (memcmp(s,"libfoo.so",10)) _exit(80);
    fprintf(stderr,"PROBE %lx %lx %lx %lx %u %zu %s %u\n",base,field,value,value-base,
        *(const volatile unsigned char*)(base+watched),name,s, (unsigned char)s[9]);
}
