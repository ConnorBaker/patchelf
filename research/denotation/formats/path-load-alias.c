#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <unistd.h>

__attribute__((constructor)) static void observe_dynamic(void) {
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR), *rx = NULL, *rw = NULL, *dyn = NULL;
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i) {
        if (ph[i].p_type == PT_PHDR && ph[i].p_vaddr != (uintptr_t)ph) _exit(93);
        if (ph[i].p_type == PT_LOAD && ph[i].p_flags == (PF_R | PF_X)) rx = ph+i;
        if (ph[i].p_type == PT_LOAD && ph[i].p_flags == (PF_R | PF_W)) rw = ph+i;
        if (ph[i].p_type == PT_DYNAMIC) dyn = ph+i;
    }
    if (!rx || !rw || !dyn) _exit(94);
    const ElfW(Dyn) *rows = (void *)dyn->p_vaddr;
    FILE *report = fopen(getenv("ELF_PROBE_OUTPUT"), "a");
    if (!report) _exit(95);
    for (size_t i = 0; rows[i].d_tag != DT_NULL; ++i) {
        if (rows[i].d_tag != DT_DEBUG && rows[i].d_tag != DT_STRTAB) continue;
        uintptr_t off = dyn->p_offset + ((uintptr_t)&rows[i].d_un.d_val - dyn->p_vaddr);
        const ElfW(Phdr) *views[] = {rx,rw};
        fprintf(report,"%d %ld",getenv("LD_BIND_NOW") != NULL,rows[i].d_tag);
        for (size_t j=0; j<2; ++j) {
            const ElfW(Phdr) *p = views[j];
            if (off<p->p_offset || off+sizeof(uintptr_t)>p->p_offset+p->p_filesz) _exit(96);
            uintptr_t addr = p->p_vaddr + off - p->p_offset;
            fprintf(report," %lx %lx",addr,*(volatile uintptr_t *)addr);
        }
        fputc('\n', report);
    }
    fclose(report);
}
