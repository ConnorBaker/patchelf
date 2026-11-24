.global _start
.text
_start:
 ldr x0,[sp]
 add x8,sp,#16
 add x8,x8,x0,lsl #3
1: ldr x0,[x8],#8
 cbnz x0,1b
 mov x20,xzr
 mov x21,xzr
2: ldp x0,x1,[x8],#16
 cmp x0,#3
 csel x20,x1,x20,eq
 cmp x0,#5
 csel x21,x1,x21,eq
 cbnz x0,2b
 ldr x1,[x20,#16]
 sub x22,x20,x1
3: cbz x21,5f
 ldr w1,[x20]
 cmp w1,#4
 b.ne 4f
 ldr x1,[x20,#16]
 add x1,x22,x1
 ldr w0,[x1,#8]
 mov w3,#0x6cb6
 movk w3,#0x63a8,lsl #16
 cmp w0,w3
 b.ne 4f
 ldr w2,[x1,#4]
 add x1,x1,#20
 mov x0,#1
 mov x8,#64
 svc #0
4: add x20,x20,#56
 sub x21,x21,#1
 b 3b
5: mov x0,#0
 mov x8,#93
 svc #0
