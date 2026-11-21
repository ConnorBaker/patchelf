.text
.globl _start
_start:
  call *slot
  movl %eax,%ebx
  movl $1,%eax
  int $0x80
