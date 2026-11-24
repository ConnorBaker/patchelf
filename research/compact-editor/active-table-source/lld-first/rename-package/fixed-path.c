#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>

static void show(const char *label, uintptr_t start, size_t size) {
    FILE *maps = fopen("/proc/self/maps","r");
    if (!maps) abort();
    char line[1024], perm[5];
    unsigned long lo, hi;
    while (fgets(line,sizeof line,maps)) {
        if (sscanf(line,"%lx-%lx %4s",&lo,&hi,perm) != 3 || perm[0]!='r' ||
            start < lo || start >= hi || size > hi-start) continue;
        fclose(maps);
        fprintf(stderr, "%s ",label);
        const volatile unsigned char *bytes = (const void *)start;
        for (size_t j = 0; j < size; ++j)
            fprintf(stderr, "%02x", bytes[j]);
        fputc('\n', stderr);
        return;
    }
    fclose(maps);
    fprintf(stderr, "%s unreadable\n", label);
}

__attribute__((constructor)) static void read_paths(void) {
    const ElfW(Phdr) *rows = (const void *)getauxval(AT_PHDR);
    uintptr_t va = strtoul(getenv("ORIGINAL_PATH_VA"), NULL, 0);
    size_t width = strtoul(getenv("PATH_READ_WIDTH"), NULL, 0);
    show("original",va,width);
    for (size_t i=0; i<getauxval(AT_PHNUM); ++i) {
        if (rows[i].p_type != PT_DYNAMIC) continue;
        const ElfW(Dyn) *d=(const void *)rows[i].p_vaddr;
        uintptr_t pool=0, idx=0;
        int found=0;
        for (size_t j=0; j<rows[i].p_memsz/sizeof(*d) && d[j].d_tag!=DT_NULL; ++j) {
            if (d[j].d_tag==DT_STRTAB) pool=d[j].d_un.d_ptr;
            if (d[j].d_tag==DT_RUNPATH) {idx=d[j].d_un.d_val; found=1;}
        }
        if (!found || !pool) abort();
        show("active",pool+idx,width);
        return;
    }
    abort();
}
