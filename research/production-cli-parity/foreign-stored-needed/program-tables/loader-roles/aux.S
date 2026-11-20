.global _start
.text
_start:
  mov x9, sp
  ldr x1, [x9], #8
  add x9, x9, x1, lsl #3
  add x9,x9,#8
1: ldr x1, [x9], #8
  cbnz x1, 1b
2: ldp x1,x2,[x9],#16
  cbz x1, 3f
  cmp x1,#3
  b.ne 2b
  mov x1,x2
  mov x0,#1
  mov x2,#16
  mov x8,#64
  svc #0
  mov x0,#0
  b 4f
3: mov x0,#1
4: mov x8,#93
  svc #0
