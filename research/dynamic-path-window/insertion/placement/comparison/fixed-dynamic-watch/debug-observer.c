#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
static int show(struct dl_phdr_info *i,size_t n,void *arg) {
    (void)n; (void)arg;
    if (i->dlpi_name[0]) return 0;
    for (size_t p=0; p<i->dlpi_phnum; p++) {
        if (i->dlpi_phdr[p].p_type!=PT_DYNAMIC) continue;
        ElfW(Dyn) *d=(void *)(i->dlpi_addr+i->dlpi_phdr[p].p_vaddr);
        int debug=0,flags=0,count=-1;
        for (; d->d_tag; d++) {
            if (d->d_tag==DT_DEBUG) debug=d->d_un.d_ptr?2:1;
            if (d->d_tag==DT_FLAGS) flags=d->d_un.d_val;
            if (d->d_tag==DT_RELACOUNT) count=(int)d->d_un.d_val;
        }
        printf("debug=%d flags=%d relative-count=%d\n",debug,flags,count);
    }
    return 1;
}
__attribute__((constructor)) static void observe(void) { dl_iterate_phdr(show,NULL); }
