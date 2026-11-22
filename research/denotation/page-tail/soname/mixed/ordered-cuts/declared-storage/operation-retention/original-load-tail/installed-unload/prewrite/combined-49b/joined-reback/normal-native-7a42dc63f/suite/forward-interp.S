.text
.global _start
.type _start,%function
_start:
    mov w6,#STRICT
    adr x9,__ehdr_start
    ldr x10,[x9,#32]
    add x10,x9,x10
    ldrh w11,[x9,#56]
    ldrh w12,[x9,#54]
4:  cbz w11,8f
    ldr w13,[x10]
    cmp w13,#2
    b.eq 5f
    add x10,x10,x12
    sub w11,w11,#1
    b 4b
5:  ldr x10,[x10,#16]
    add x10,x9,x10
6:  ldp x13,x14,[x10],#16
    cbz x13,8f
    cmp x13,#15
    b.eq 7f
    cmp x13,#29
    b.ne 6b
7:  cbz w6,8f
    mov w0,#127
    mov w8,#93
    svc #0
8:
    ldr x0,[sp]
    add x1,sp,#16
    add x1,x1,x0,lsl #3
1:  ldr x2,[x1],#8
    cbnz x2,1b
2:  ldp x2,x3,[x1],#16
    cbz x2,3f
    cmp x2,#9
    b.ne 2b
    br x3
3:  mov x0,#100
    mov x8,#93
    svc #0
.size _start,.-_start
.global probe
.type probe,%function
probe:
    mov w0,#47
    ret
.size probe,.-probe
