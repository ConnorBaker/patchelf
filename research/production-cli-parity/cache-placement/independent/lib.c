#define _GNU_SOURCE
#include <assert.h>
#include <elf.h>
#include <link.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
volatile unsigned char bss[16*1024*1024];
static int visit(struct dl_phdr_info *im,size_t size,void *arg){
    (void)size;
    Dl_info di;
    assert(dladdr((void*)visit,&di));
    if((uintptr_t)di.dli_fbase!=im->dlpi_addr) return 0;
    int fd=open(im->dlpi_name,O_RDONLY);
    assert(fd>=0);
    Elf64_Ehdr e;assert(pread(fd,&e,sizeof(e),0)==sizeof(e));
    size_t n=e.e_phnum*e.e_phentsize;
    void *disk=malloc(n);
    assert(pread(fd,disk,n,e.e_phoff)==(ssize_t)n);
    assert((uintptr_t)im->dlpi_phdr-im->dlpi_addr==e.e_phoff && !memcmp(im->dlpi_phdr,disk,n));
    free(disk);
    int phts=0,notes=0;
    for(unsigned i=0;i<im->dlpi_phnum;i++){
        Elf64_Phdr p=im->dlpi_phdr[i];
        if(p.p_type==PT_PHDR) {assert(p.p_offset==e.e_phoff && p.p_filesz==n);phts++;}
        if(p.p_type==PT_NOTE && p.p_filesz>32){
            const void *live=(void*)(im->dlpi_addr+p.p_vaddr);
            if (p.p_filesz>20 && !memcmp((const char*)live+12,"NixOS\0",6)) {
                disk=malloc(p.p_filesz);
                assert(pread(fd,disk,p.p_filesz,p.p_offset)==(ssize_t)p.p_filesz && !memcmp(disk,live,p.p_filesz));
                free(disk);notes++;
            }
        }
    }
    close(fd);assert(phts==*(int*)arg && notes==*(int*)arg);return 1;
}
int verify(int expect){
    assert(dl_iterate_phdr(visit,&expect));
    for(unsigned i=0;i<sizeof bss;i++) assert(bss[i]==0);
    bss[sizeof bss-1]=1;return 46;
}
