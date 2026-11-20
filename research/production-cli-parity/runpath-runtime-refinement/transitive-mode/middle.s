.globl choice
.type choice,@function
.text
choice:
 pushl %ebx
 call 1f
1: popl %ebx
 addl $_GLOBAL_OFFSET_TABLE_+(.-1b), %ebx
 call patchmodeleaf@PLT
 popl %ebx
 ret
.section .note.GNU-stack,"",@progbits
