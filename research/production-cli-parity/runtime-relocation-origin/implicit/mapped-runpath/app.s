.globl _start
.text
_start:
 call 1f
1: popl %ebx
 addl $_GLOBAL_OFFSET_TABLE_+(.-1b), %ebx
 call choice@PLT
 movl %eax,%ebx
 movl $1,%eax
 int $0x80
.section .note.GNU-stack,"",@progbits
