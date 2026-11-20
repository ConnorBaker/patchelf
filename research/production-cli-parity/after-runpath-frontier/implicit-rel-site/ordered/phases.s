.text
.global _start
_start:
 call 1f
1:pop %ebx
 .byte 0x81,0xeb
pc_rva:
 .long 0
 sub $12,%esp
 mov %ebx,0(%esp)
 .byte 0x8d,0x8b
site_rva:
 .long 0
 mov (%ecx),%eax
 mov %eax,4(%esp)
 mov 4(%ecx),%eax
 mov %eax,8(%esp)
 mov $4,%eax
 mov $1,%ebx
 mov %esp,%ecx
 mov $12,%edx
 int $0x80
 mov $1,%eax
 xor %ebx,%ebx
 int $0x80
.data
.balign 4
slots:
.long _start
.long _start
normal:
.long 0x12345678
.long 0xa1b2c3d4
carry:
.long 0xffff5678
.long 0xa1b2c3d4
.balign 4
split:
.short 0x7f34
.bss
.space 16
.section .trailer,"",@progbits
.byte 0xfe,0xca,0xbe,0xba
.section .note.GNU-stack,"",@progbits
