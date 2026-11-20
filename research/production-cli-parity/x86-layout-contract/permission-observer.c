#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <signal.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdint.h>
#include <sys/auxv.h>
static sigjmp_buf jb;
static void fault(int n) { siglongjmp(jb,n); }
static int writable(volatile unsigned char *p) { if(sigsetjmp(jb,1)) return 0; unsigned char b=*p; *p=b; return 1; }
int main(void) {
 signal(SIGSEGV,fault); signal(SIGBUS,fault);
 Elf64_Phdr *ph=(void*)getauxval(AT_PHDR); unsigned long n=getauxval(AT_PHNUM);
 Elf64_Addr dyn=0,lo=0,hi=0;unsigned loads=0;int wx=0;
 for(unsigned i=0;i<n;i++) {
  if(ph[i].p_type==PT_DYNAMIC) dyn=ph[i].p_vaddr;
  if(ph[i].p_type==PT_GNU_RELRO) {lo=ph[i].p_vaddr;hi=lo+ph[i].p_memsz;}
  if(ph[i].p_type==PT_LOAD) {loads++;wx|=(ph[i].p_flags&3)==3;}
 }
 printf("phdr=%lx count=%lu dynamic=%lx relro=%lx:%lx dynamic_in_relro=%d dynamic_writable=%d text_writable=%d wx_load=%d loads=%u\n",(unsigned long)ph,n,dyn,lo,hi,lo<=dyn&&dyn<hi,writable((void*)dyn),writable((void*)(uintptr_t)main),wx,loads);
 return 0;
}
