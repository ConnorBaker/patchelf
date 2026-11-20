.section .data.rel.ro,"aw"
.balign 8
.zero 96
.text
.globl EXPORT_NAME
.type EXPORT_NAME,%function
EXPORT_NAME:
 mov w0,#42
 ret
.section .note.GNU-stack,"",%progbits
