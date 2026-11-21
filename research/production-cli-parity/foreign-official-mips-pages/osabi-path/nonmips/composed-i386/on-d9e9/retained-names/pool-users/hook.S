.text
.globl abcdef
.type abcdef,@function
abcdef:
    push %ebx
    call 1f
1:  pop %ecx
    add $(message-1b), %ecx
    mov $4, %eax
    mov $1, %ebx
    mov $5, %edx
    int $0x80
    pop %ebx
    ret
message: .ascii "HOOK\n"
.size abcdef, .-abcdef
.section .note.GNU-stack,"",@progbits
