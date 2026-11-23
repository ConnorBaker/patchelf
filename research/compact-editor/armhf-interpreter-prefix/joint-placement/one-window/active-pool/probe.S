/* Probe a Linux i386 ET_EXEC from its initial stack. 77 means the same-byte
   store succeeded; 78 means a required runtime table was missing. */
.text
.globl _start
_start:
  movl %esp,%esi
  lodsl
  leal 4(%esi,%eax,4),%esi
env:
  lodsl
  testl %eax,%eax
  jnz env
  xorl %edi,%edi
  xorl %ecx,%ecx
aux:
  lodsl
  movl (%esi),%edx
  addl $4,%esi
  cmpl $3,%eax /* AT_PHDR */
  cmovel %edx,%edi
  cmpl $5,%eax /* AT_PHNUM */
  cmovel %edx,%ecx
  testl %eax,%eax
  jnz aux
  testl %edi,%edi
  jz missing
  testl %ecx,%ecx
  jz missing
phdr:
  cmpl $2,(%edi)
  je dynamic
  addl $32,%edi
  loop phdr
  jmp missing
dynamic:
  movl 8(%edi),%esi
  movl 16(%edi),%ecx
  shrl $3,%ecx
  jecxz missing
tag:
  lodsl
  movl (%esi),%edi
  addl $4,%esi
  testl %eax,%eax
  jz missing
  cmpl $5,%eax /* DT_STRTAB */
  je pool
  loop tag
  jmp missing
pool:
  movb (%edi),%al
#ifdef STORE
  movb %al,(%edi)
#else
  nop
  nop
#endif
  movl $77,%ebx
  jmp finish
missing:
  movl $78,%ebx
finish:
  movl $1,%eax
  int $0x80
