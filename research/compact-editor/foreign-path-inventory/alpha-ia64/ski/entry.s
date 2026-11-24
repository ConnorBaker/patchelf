    .text
    .align 32
    .global observe#
    .proc observe#
observe:
    .prologue
    .save ar.pfs, r33
    alloc r33 = ar.pfs, 0, 3, 3, 0
    .save rp, r32
    mov r32 = b0
    mov r34 = r1
    .body
    movl out0 = 0x40000000000004f0
    br.call.sptk.many b0 = _Unwind_FindEnclosingFunction#
    ;;
    mov r1 = r34
    movl r14 = 0x40000000000004e0
    ;;
    cmp.eq p6,p7 = r8,r14
    ;;
(p6) addl out1 = @gprel(found),gp
(p7) addl out1 = @gprel(missed),gp
    mov out0 = 1
    mov out2 = 8
    br.call.sptk.many b0 = write#
    ;;
    mov r1 = r34
    mov ar.pfs = r33
    mov b0 = r32
    br.ret.sptk.many b0
    .endp observe#
    .section .rodata
found: .ascii "entry=1\n"
missed: .ascii "entry=0\n"
