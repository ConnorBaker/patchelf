/* i386 test consumer, installed at the fixture's existing entry. */
.text
.globl _start
_start:
  mov (%esp), %eax
  lea 8(%esp,%eax,4), %esi
  sub $12, %esp
next_env:
  lodsl
  test %eax, %eax
  jnz next_env
next_aux:
  lodsl
  mov (%esi), %ecx
  add $4, %esi
  test %eax, %eax
  jz report
  cmp $3, %eax
  jb next_aux
  cmp $5, %eax
  ja next_aux
  mov %ecx, -12(%esp,%eax,4)  /* AT_PHDR, AT_PHENT, AT_PHNUM */
  jmp next_aux
report:
  mov %esp, %ecx
  mov $12, %edx
  call emit
  mov 4(%esp), %edi
  imul 8(%esp), %edi
  mov (%esp), %ecx
  mov %edi, %edx
  call emit
  mov $0x8048000, %ecx        /* original linked header address */
  mov $52, %edx
  call emit
  mov $0x8048000, %ebx
  add 28(%ebx), %ebx         /* linked header + its own e_phoff */
  push %ebx
  mov %esp, %ecx
  mov $4, %edx
  call emit
  mov (%esp), %ecx
  mov %edi, %edx
  call emit
  push %eax                   /* byte count or -EFAULT */
  mov %esp, %ecx
  mov $4, %edx
  call emit
  xor %ebx, %ebx
  mov $1, %eax
  int $0x80
emit:
  mov $1, %ebx
  mov $4, %eax
  int $0x80
  ret
