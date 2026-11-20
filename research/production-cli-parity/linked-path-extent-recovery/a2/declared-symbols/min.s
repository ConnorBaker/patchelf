.section .data.rel.ro,"aw"
.balign 8
.zero 64
.section .text
.globl stub
.type stub,%function
stub:
ret
.section .note.GNU-stack,"",%progbits
