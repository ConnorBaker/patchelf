#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdint.h>
static int observe(struct dl_phdr_info *m, size_t size, void *unused) {
    (void)size;
    (void)unused;
    if (m->dlpi_name[0]) return 0;
    for (size_t i=0;i<m->dlpi_phnum;i++) {
        const ElfW(Phdr) *p=&m->dlpi_phdr[i];
        if (p->p_type!=PT_DYNAMIC) continue;
        const ElfW(Dyn) *r=(const ElfW(Dyn)*)(m->dlpi_addr+p->p_vaddr);
        for (size_t j=0;j<p->p_memsz/sizeof(*r)&&r[j].d_tag!=DT_NULL;j++)
            if (r[j].d_tag==DT_STRSZ||r[j].d_tag==DT_RPATH||r[j].d_tag==DT_RUNPATH)
                fprintf(stderr,"observed %ld value %lu field %zu\n",(long)r[j].d_tag,(unsigned long)r[j].d_un.d_val,j);
    }
    return 1;
}
__attribute__((constructor)) static void report(void) { dl_iterate_phdr(observe,0); }
