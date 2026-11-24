#define _GNU_SOURCE
#include <link.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct obs { const char *path; uintptr_t base; uintptr_t neighbor; };
static int visitor(struct dl_phdr_info *p,size_t n,void *arg){
    struct obs *o=arg;
    if(strcmp(o->path,p->dlpi_name)) return 0;
    uintptr_t start=(uintptr_t)p->dlpi_phdr, end=start+p->dlpi_phnum*sizeof(*p->dlpi_phdr);
    FILE *f=fopen(o->path,"rb");
    ElfW(Ehdr) h;
    if(!f || fread(&h,sizeof h,1,f)!=1 || fclose(f) || h.e_phnum!=p->dlpi_phnum ||
       h.e_phentsize!=sizeof(*p->dlpi_phdr)) return 0;
    int same_origin=0;
    for(unsigned i=0;i<p->dlpi_phnum;++i){
        const ElfW(Phdr) *l=&p->dlpi_phdr[i];
        if(l->p_type==PT_LOAD && h.e_phoff>=l->p_offset &&
           h.e_phoff+end-start<=l->p_offset+l->p_filesz &&
           p->dlpi_addr+l->p_vaddr+h.e_phoff-l->p_offset==start) same_origin=1;
    }
    if(!same_origin) return 0;
    printf("headers %u tail_in_buf %d ends_at_neighbor %d\n",p->dlpi_phnum,
        start>=o->base && end<=o->base+1024,end==o->neighbor);
    return 1;
}
int main(int argc,char **argv){
    void *h=dlopen(argv[1],RTLD_NOW);
    if(!h){fprintf(stderr,"%s\n",dlerror());return 1;}
    struct obs o={argv[1],(uintptr_t)dlsym(h,"phdr_buf"),(uintptr_t)dlsym(h,"buf")};
    if(!o.base || !o.neighbor) return 2;
    return !dl_iterate_phdr(visitor,&o);
}
