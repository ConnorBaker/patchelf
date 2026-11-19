#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>
static int perms(uintptr_t address,char result[5]){
  FILE *f=fopen("/proc/self/maps","r"); char row[512];
  while(fgets(row,sizeof(row),f)){ unsigned long lo,hi; char mode[5]; if(sscanf(row,"%lx-%lx %4s",&lo,&hi,mode)==3 && lo<=address && address<hi){memcpy(result,mode,5);fclose(f);return 1;}}
  fclose(f);return 0;
}
static int inspect(struct dl_phdr_info *i,size_t sz,void *arg){
  if(*i->dlpi_name) return 0;
  Elf64_Ehdr e; int fd=open("/proc/self/exe",O_RDONLY);
  if(pread(fd,&e,sizeof(e),0)!=sizeof(e)) _exit(91);
  size_t bytes=e.e_phnum*e.e_phentsize; Elf64_Phdr *file=malloc(bytes); if(pread(fd,file,bytes,e.e_phoff)!=bytes) _exit(92);
  uintptr_t base=i->dlpi_addr,aux=getauxval(AT_PHDR);
  if(aux!=(uintptr_t)i->dlpi_phdr || aux!=base+e.e_phoff || getauxval(AT_PHNUM)!=e.e_phnum || memcmp(file,(void*)aux,bytes)) _exit(93);
  char pht[5]={0},relro[5]={0},bss[5]={0};
  if(!perms(aux,pht)||!perms(base+0x1fd70,relro)||!perms(base+0x20018,bss)) _exit(94);
  if(relro[0]!='r'||relro[1]=='w'||bss[1]!='w') _exit(95);
  const unsigned char *ptr=(const unsigned char*)(base+0x20018);
  for(size_t n=0;n<16ul*1024*1024;n++) if(ptr[n]) _exit(96);
  fprintf(stderr,"AT_PHDR=base+0x%lx tablebytes=%zu PHT=%s RELRO=%s BSS=%s zeros=16777216\n",(unsigned long)(aux-base),bytes,pht,relro,bss);
  close(fd);free(file);return 1;
}
__attribute__((constructor)) static void observe(void){ if(!dl_iterate_phdr(inspect,NULL)) _exit(97); }
