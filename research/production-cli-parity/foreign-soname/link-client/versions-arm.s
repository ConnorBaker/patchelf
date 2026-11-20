.syntax unified
.arch armv7-a
.fpu vfpv3-d16
.eabi_attribute 28, 1
.text
.global _start
_start:
    mov r4, sp
    ldr r0, [r4, #8]       @ library pathname
    mov r1, #2
    bl dlopen
    cmp r0, #0
    beq open_failed
    mov r5, r0
    ldr r1, =symbol
    ldr r2, [r4, #12]      @ requested symbol version
    bl dlvsym
    cmp r0, #0
    beq missing
    mov r6, r0
    mov r0, #1
    blx r6                 @ compressBound(1)
    b exit
open_failed:
    mov r0, #21
    b exit
missing:
    mov r0, #92
exit:
    mov r7, #1
    svc #0
.section .rodata
symbol: .asciz "compressBound"
.section .note.GNU-stack,"",%progbits
