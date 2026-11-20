.text
.global _start
_start:
 call 1f
1:pop %ebx
 .byte 0x81,0xeb
pc_rva:
 .long 0
 .byte 0x8b,0x8b
disp:
 .long 0
 mov (%ebx,%ecx),%eax
 call *%eax
 mov %eax,%ebx
 mov $1,%eax
 int $0x80
.section .funcA,"ax",@progbits
.global markA
markA: mov $35,%eax
 ret
.section .funcB,"ax",@progbits
.global markB
markB: mov $88,%eax
 ret
.data
original:
 .long markA
.section .note.GNU-stack,"",@progbits
