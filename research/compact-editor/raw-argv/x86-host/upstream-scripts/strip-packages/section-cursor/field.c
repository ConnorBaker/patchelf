#include <elf.h>
#include <stdio.h>
extern Elf64_Dyn _DYNAMIC[];
__asm__(".globl saved\n.type saved, %object\n.set saved,0\n.size saved,1");
unsigned char workspace[333333];
int main(void) {
  for (Elf64_Dyn *d=_DYNAMIC; d->d_tag; ++d)
    if(d->d_tag==DT_STRTAB) {
      workspace[sizeof workspace-1]=17;
      printf("%u %u\n",(unsigned char)d->d_un.d_ptr,workspace[sizeof workspace-1]);
      return 0;
    }
  return 1;
}
