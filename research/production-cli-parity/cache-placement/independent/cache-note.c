#define _GNU_SOURCE
#include <assert.h>
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>

static void read_at(int fd, void *dst, size_t size, off_t pos) {
    assert(pread(fd, dst, size, pos) == (ssize_t) size);
}
static void access_at(const void *p, char perms[5]) {
    FILE *m = fopen("/proc/self/maps","r");
    assert(m);
    char line[512];
    while (fgets(line,sizeof line,m)) {
        unsigned long a,b;
        if (sscanf(line,"%lx-%lx %4s",&a,&b,perms)==3 &&
            a <= (uintptr_t)p && (uintptr_t)p < b) { fclose(m);return; }
    }
    abort();
}
static int observe(struct dl_phdr_info *im, size_t size, void *unused) {
    (void)size; (void)unused;
    if (im->dlpi_name[0]) return 0;
    int fd = open("/proc/self/exe",O_RDONLY);
    assert(fd>=0);
    Elf64_Ehdr h; read_at(fd,&h,sizeof h,0);
    assert(h.e_phnum==im->dlpi_phnum && getauxval(AT_PHNUM)==h.e_phnum &&
           getauxval(AT_PHENT)==sizeof(Elf64_Phdr) && getauxval(AT_PHDR)==(uintptr_t)im->dlpi_phdr);
    size_t psize=h.e_phnum*h.e_phentsize;
    unsigned char *table=malloc(psize); read_at(fd,table,psize,h.e_phoff);
    assert(!memcmp(table,im->dlpi_phdr,psize));
    free(table);
    Elf64_Shdr *rows=malloc(h.e_shnum*h.e_shentsize);
    read_at(fd,rows,h.e_shnum*h.e_shentsize,h.e_shoff);
    Elf64_Shdr names=rows[h.e_shstrndx];
    char *strings=malloc(names.sh_size); read_at(fd,strings,names.sh_size,names.sh_offset);
    unsigned matches=0;
    for (size_t i=0;i<h.e_shnum;i++) {
        Elf64_Shdr s=rows[i];
        if (strcmp(strings+s.sh_name,".note.nixos.ldcache")) continue;
        assert(s.sh_type==SHT_NOTE && (s.sh_flags&SHF_ALLOC) && s.sh_size>0);
        const unsigned char *live=(const unsigned char *)(im->dlpi_addr+s.sh_addr);
        unsigned char *disk=malloc(s.sh_size); read_at(fd,disk,s.sh_size,s.sh_offset);
        assert(!memcmp(disk,live,s.sh_size));free(disk);
        unsigned load=0,note=0;
        for(size_t j=0;j<im->dlpi_phnum;j++){
            Elf64_Phdr p=im->dlpi_phdr[j];
            if(p.p_type==PT_LOAD && s.sh_offset>=p.p_offset &&
              s.sh_offset+s.sh_size<=p.p_offset+p.p_filesz){
                assert(p.p_vaddr+(s.sh_offset-p.p_offset)==s.sh_addr && p.p_flags==PF_R);load++;
            }
            if(p.p_type==PT_NOTE && p.p_offset==s.sh_offset && p.p_vaddr==s.sh_addr && p.p_filesz==s.sh_size) note++;
        }
        char mode[5]; access_at(live,mode);
        assert(!strcmp(mode,"r--p") && load==1 && note==1);
        fprintf(stderr,"cache bytes=%zu file=%#lx object=%#lx memory=%s phnum=%u\n",(size_t)s.sh_size,s.sh_offset,s.sh_addr,mode,h.e_phnum);
        matches++;
    }
    assert(matches==1); free(strings);free(rows);close(fd); return 1;
}
__attribute__((constructor)) static void inspect(void){assert(dl_iterate_phdr(observe,NULL));}
