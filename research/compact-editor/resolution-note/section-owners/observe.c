#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct check { const char *path; int argc; char **extra; };

static void hex(const unsigned char *p, size_t n) {
    for (size_t i=0; i<n; ++i) printf("%02x",p[i]);
    putchar('\n');
}
static int observe(struct dl_phdr_info *o, size_t size, void *arg) {
    struct check *c = arg;
    if (strcmp(o->dlpi_name,c->path)) return 0;
    printf("headers %u\n",(unsigned)o->dlpi_phnum);
    for (unsigned i=0; i<o->dlpi_phnum; ++i) {
        const ElfW(Phdr) *ph = &o->dlpi_phdr[i];
        if (ph->p_type != PT_NOTE && ph->p_type != PT_GNU_PROPERTY) continue;
        printf("segment %x %lx ",ph->p_type,(unsigned long)ph->p_vaddr);
        hex((const void *)(o->dlpi_addr+ph->p_vaddr),ph->p_filesz);
    }
    for (int j=0; j<c->argc; j+=2) {
        uintptr_t va = strtoul(c->extra[j],NULL,0);
        size_t n = strtoul(c->extra[j+1],NULL,0);
        printf("fixed %lx ",(unsigned long)va);
        hex((const void *)(o->dlpi_addr+va),n);
    }
    return 1;
}
int main(int argc, char **argv) {
    if (argc<2 || argc%2) return 2;
    void *lib = dlopen(argv[1],RTLD_NOW);
    if (!lib) { fprintf(stderr,"%s\n",dlerror()); return 3; }
    struct check c = {argv[1],argc-2,argv+2};
    if (!dl_iterate_phdr(observe,&c)) return 4;
    int (*test)(void) = dlsym(lib,"package_status");
    if (!test) return 5;
    printf("package %d\n",test());
}
