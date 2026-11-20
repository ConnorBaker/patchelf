.syntax unified
.arch armv7-a
.fpu vfpv3-d16
.eabi_attribute 28, 1
.text
.global _start
_start:
    mov r4, sp
    ldr r0, [r4, #8]          @ explicitly supplied library pathname
    mov r1, #2                 @ RTLD_NOW
    bl dlopen
    cmp r0, #0
    beq open_failed
    mov r5, r0
    ldr r1, =symbol
    bl dlsym
    cmp r0, #0
    beq symbol_failed
    blx r0                     @ zlibVersion()
    mov r1, r0
    mov r0, #1
    mov r2, #5
    mov r7, #4                 @ write(1, version, 5)
    svc #0
    ldr r0, [r4, #12]          @ lookup by purported loaded SONAME
    mov r1, #6                 @ RTLD_NOW | RTLD_NOLOAD
    bl dlopen
    cmp r0, r5
    moveq r0, #0
    movne r0, #23
    b exit
open_failed:
    mov r0, #21
    b exit
symbol_failed:
    mov r0, #22
exit:
    mov r7, #1
    svc #0
.section .rodata
symbol: .asciz "zlibVersion"
.section .note.GNU-stack,"",%progbits
