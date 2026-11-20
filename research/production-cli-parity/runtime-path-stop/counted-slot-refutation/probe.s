.section .text
.global probe
.type probe,%function
probe:
  mov w0, #42
  ret
.section .rodata,"a"
.ascii "/p\0other\0/p\0third\0"
.section .note.GNU-stack,"",%progbits
