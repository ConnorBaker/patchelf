#define _GNU_SOURCE
#include <link.h>
#include <elf.h>
#include <unistd.h>
#include <stdlib.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
static int seen;
static int inspect(struct dl_phdr_info *p, size_t ignored, void *arg) {
  int main = !p->dlpi_name[0];
  if (!main && !strstr(p->dlpi_name,"libstdc++")) return 0;
  const char *name=main ? getenv("PACKAGE_EXE") : p->dlpi_name;
  int fd=open(name,O_RDONLY);
  Elf64_Ehdr e;
  if (pread(fd,&e,sizeof e,0)!=sizeof e || e.e_phnum!=p->dlpi_phnum) _exit(91);
  size_t len=e.e_phentsize*e.e_phnum;
  Elf64_Phdr *ph=malloc(len);
  if (pread(fd,ph,len,e.e_phoff)!=len || memcmp(ph,p->dlpi_phdr,len)) _exit(92);
  unsigned owners=0,explicit=0;
  for (unsigned i=0;i<e.e_phnum;i++) {
    if (ph[i].p_type==PT_PHDR) {
      if (p->dlpi_addr+ph[i].p_vaddr!=(size_t)p->dlpi_phdr) _exit(93); explicit++;
    }
    if (ph[i].p_type==PT_LOAD && ph[i].p_offset<=e.e_phoff && e.e_phoff+len<=ph[i].p_offset+ph[i].p_filesz) {
      if (p->dlpi_addr+ph[i].p_vaddr+(e.e_phoff-ph[i].p_offset)!=(size_t)p->dlpi_phdr) _exit(94); owners++;
    }
  }
  if (owners!=1 || (main && (getauxval(AT_PHDR)!=(size_t)p->dlpi_phdr || getauxval(AT_PHNUM)!=e.e_phnum))) _exit(95);
  fprintf(stderr,"observed %s file=0x%lx va=0x%lx rows=%u PT_PHDR=%u\n",main?"main":name,e.e_phoff,(size_t)p->dlpi_phdr-p->dlpi_addr,e.e_phnum,explicit);
  close(fd); free(ph); seen++; return 0;
}
__attribute__((constructor)) static void start(void) { dl_iterate_phdr(inspect,0); if(seen!=2) _exit(96); }
