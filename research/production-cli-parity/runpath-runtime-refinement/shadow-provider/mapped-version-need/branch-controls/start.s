.text
.globl _start
_start:
    call choice@PLT
    mov %eax,%ebx
    mov $1,%eax
    int $0x80
