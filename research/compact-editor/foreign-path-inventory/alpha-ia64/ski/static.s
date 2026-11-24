    .text
    .global _start
    .proc _start
_start:
    .prologue
    .save ar.pfs, r33
    alloc r33=ar.pfs,0,2,1,0
    .body
    mov r15=1025
    mov out0=42
    break 0x100000
    .endp _start
