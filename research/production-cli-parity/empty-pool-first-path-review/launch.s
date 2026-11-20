.text
.global _start
.hidden _start
.type _start,%function
_start:
 mov x0,#37
 mov x8,#93
 svc #0
.section .note.GNU-stack,"",%progbits
