#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
struct request {
    const char *name;
    uintptr_t addr;
    size_t len;
};
static int read_names(struct dl_phdr_info *image, size_t count, void *arg) {
    struct request *r=arg;
    if (strcmp(image->dlpi_name,r->name)) return 0;
    for (int i=0;i<image->dlpi_phnum;i++) {
        const ElfW(Phdr) *p=image->dlpi_phdr+i;
        if (p->p_type==PT_LOAD && (p->p_flags & PF_R) && p->p_vaddr<=r->addr &&
            r->addr+r->len<=p->p_vaddr+p->p_filesz) {
            if (fwrite((void *)(image->dlpi_addr+r->addr),1,r->len,stdout)!=r->len) return 3;
            return 1;
        }
    }
    return 2;
}
int main(int n,char **v) {
    if(n!=4) return 4;
    if(!dlopen(v[1],RTLD_NOW)) return 5;
    struct request req={v[1],strtoul(v[2],NULL,0),strtoul(v[3],NULL,0)};
    int status=dl_iterate_phdr(read_names,&req);
    return status==1?0:status+10;
}
