#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stddef.h>

#ifdef OPEN_OBJECT
#include <dlfcn.h>
#include <link.h>
#include <unistd.h>
static void bytes(const void *p, size_t n) { (void)write(1,p,n); }
#else
static void bytes(const void *p, size_t n) {
    register long fd __asm__("x0") = 1;
    register const void *ptr __asm__("x1") = p;
    register size_t count __asm__("x2") = n;
    register long number __asm__("x8") = 64;
    __asm__ volatile ("svc #0" : "+r"(fd) : "r"(ptr),"r"(count),"r"(number) : "memory");
}
#endif

/* The test prints the first 16 table bytes and the raw resident NOTE windows.
   Its files all have one complete first LOAD and NOTE windows below 256 B. */
static void observe(uintptr_t base, const Elf64_Phdr *rows, size_t count) {
    bytes(rows,16);
    for (size_t i=0; i<count; ++i) {
        const Elf64_Phdr *p=rows+i;
        if (p->p_type != PT_NOTE || p->p_memsz > 256) continue;
        for (size_t j=0; j<count; ++j) {
            const Elf64_Phdr *l=rows+j;
            if (l->p_type==PT_LOAD && p->p_vaddr>=l->p_vaddr &&
                p->p_memsz<=l->p_memsz && p->p_vaddr-l->p_vaddr<=l->p_memsz-p->p_memsz) {
                bytes((const void *)(base+p->p_vaddr),p->p_memsz);
                break;
            }
        }
    }
}

#ifdef OPEN_OBJECT
int main(int argc,char **argv) {
    if (argc != 2) return 2;
    void *h=dlopen(argv[1],RTLD_NOW);
    struct link_map *map;
    const Elf64_Phdr *rows;
    if (!h || dlinfo(h,RTLD_DI_LINKMAP,&map)) return 3;
    int n=dlinfo(h,RTLD_DI_PHDR,&rows);
    if (n <= 0) return 4;
    observe(map->l_addr,rows,n);
    return 0;
}
#else
extern const unsigned char __ehdr_start[] __attribute__((visibility("hidden")));
__asm__(".text\n.global _start\n_start:\nmov x0,sp\nbl start_c\nmov x8,#93\nsvc #0");
__attribute__((visibility("hidden"))) long start_c(uintptr_t *sp) {
    uintptr_t *aux=sp+(*sp)+2;
    while (*aux++) {}
    const Elf64_Phdr *rows=0;
    size_t count=0;
    for (;aux[0];aux+=2) {
        if (aux[0]==AT_PHDR) rows=(const Elf64_Phdr *)aux[1];
        if (aux[0]==AT_PHNUM) count=aux[1];
    }
    if (!rows || !count) return 3;
    observe((uintptr_t)__ehdr_start,rows,count);
    return 0;
}
#endif
