#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <unistd.h>
/* A packaging client explicitly elects the byte advertised by its private
   program-header type. Compare its file and mapped readings in one process. */
int main(void) {
    const Elf64_Phdr *headers=(void *)getauxval(AT_PHDR);
    size_t count=getauxval(AT_PHNUM);
    uintptr_t bias=0;
    for(size_t i=0;i<count;i++) if(headers[i].p_type==PT_PHDR) {
        bias=(uintptr_t)headers-headers[i].p_vaddr; break;
    }
    for(size_t i=0;i<count;i++) if(headers[i].p_type==0x600000fb) {
        const Elf64_Phdr *p=&headers[i]; unsigned char file=0;
        int fd=open("/proc/self/exe",O_RDONLY);
        if(fd<0 || p->p_filesz!=1 || pread(fd,&file,1,p->p_offset)!=1) return 5;
        close(fd); printf("%02x/%02x\n",file,*(const unsigned char *)(bias+p->p_vaddr));
    }
    FILE *maps=fopen("/proc/self/maps","r"); char *line=NULL;
    size_t cap=0; unsigned long lo,hi,base=getauxval(AT_BASE);
    if(!maps) return 2;
    while(getline(&line,&cap,maps)>0)
        if(sscanf(line,"%lx-%lx",&lo,&hi)==2 && lo<=base && base<hi) {
            char *p=line; while(*p && *p!='/') ++p;
            fputs(p,stdout);return *p=='/' ? 0:3;
        }
    return 4;
}
