.text
.global _start
.type _start,%function
_start:
    bti c
    mov x29, xzr
    mov x30, xzr
    ldr x0, [sp]
    add x1, sp, 8
    bl main
    bl exit
.size _start, .-_start
.section .note.gnu.property, "a"
.balign 8
.long 4,16,5
.asciz "GNU"
.long 0xc0000000,4,1,0
.section .note.GNU-stack, "",%progbits
