#define _GNU_SOURCE
#include <link.h>
#include <sys/auxv.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int lookup(uintptr_t va, char mode[5]) {
    FILE *f=fopen("/proc/self/maps","r"); char line[1000]; unsigned long lo,hi; int found=0;
    if(!f) return 0;
    while(fgets(line,sizeof(line),f)) {
        if(sscanf(line,"%lx-%lx %4s",&lo,&hi,mode)==3 && va>=lo && va<hi) { found=1; break; }
    }
    fclose(f); return found;
}
static int readmain(struct dl_phdr_info *m,size_t size,void *unused) {
    if(*m->dlpi_name) return 0;
    uintptr_t base=m->dlpi_addr; const ElfW(Phdr) *ph=m->dlpi_phdr; char mode[5];
    fprintf(stderr,"phtVA=%lx auxVA=%lx count=%u page=%lu\n",(uintptr_t)ph-base,getauxval(AT_PHDR)-base,m->dlpi_phnum,getauxval(AT_PAGESZ));
    for(unsigned j=0;j<m->dlpi_phnum;j++) {
        if(ph[j].p_type==PT_DYNAMIC){
            const ElfW(Dyn)*d=(void*)(base+ph[j].p_vaddr);
            uintptr_t pool=0,idx=0; size_t len=0;
            for(;d->d_tag!=DT_NULL;d++) {
                if(d->d_tag==DT_STRTAB)pool=d->d_un.d_ptr;
                if(d->d_tag==DT_STRSZ)len=d->d_un.d_val;
                if(d->d_tag==DT_RPATH||d->d_tag==DT_RUNPATH)idx=d->d_un.d_val;
            }
            if(pool<base)pool+=base;
            if(lookup(pool,mode))fprintf(stderr,"poolVA=%lx flags=%s bytes=%zu path=%s\n",pool-base,mode,len,(char*)(pool+idx));
        }
        if(ph[j].p_type==PT_LOAD && ph[j].p_memsz>ph[j].p_filesz){
            unsigned char *bs=(void*)(base+ph[j].p_vaddr+ph[j].p_filesz);
            fprintf(stderr,"bssVA=%lx ",(uintptr_t)bs-base);
            size_t n=ph[j].p_memsz-ph[j].p_filesz;
            if(n>128)n=128;
            for(size_t i=0;i<n;i++)fprintf(stderr,"%02x",bs[i]);
            fprintf(stderr,"\n");
        }
    }
    uintptr_t elected=base+0x20010;
    if(lookup(elected,mode) && mode[0]=='r'){
        fprintf(stderr,"electedBss20010=");
        for(unsigned k=0;k<8;k++)fprintf(stderr,"%02x",((unsigned char*)elected)[k]);
        fprintf(stderr,"\n");
    }
    uintptr_t inside=base+0x8000;
    if(lookup(inside,mode) && mode[0]=='r')fprintf(stderr,"VA8000=%s %02x\n",mode,*(unsigned char*)inside);
    else fprintf(stderr,"VA8000=%s\n",lookup(inside,mode) ? mode : "unmapped");
    uintptr_t alias=base+0x10000;
    if(lookup(alias,mode) && mode[0]=='r')fprintf(stderr,"VA10000=%s %02x\n",mode,*(unsigned char*)alias);
    return 1;
}
__attribute__((constructor)) static void init(void){dl_iterate_phdr(readmain,NULL);}
