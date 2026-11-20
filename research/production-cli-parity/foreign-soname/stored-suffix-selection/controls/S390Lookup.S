.text
.globl _start
.type _start,@function
_start:
  lgr %r7,%r15
  aghi %r15,-160
  lg %r2,16(%r7)
  lghi %r3,2
  brasl %r14,dlopen@PLT
  ltgr %r8,%r2
  jz fail
  larl %r3,name
  brasl %r14,dlsym@PLT
  ltgr %r1,%r2
  jz fail
  basr %r14,%r1
  larl %r3,expected
  clc 0(6,%r2),0(%r3)
  jne fail
  lg %r2,24(%r7)
  lghi %r3,6
  brasl %r14,dlopen@PLT
  cgr %r2,%r8
  jne handlefail
  lgr %r2,%r8
  larl %r3,bound
  lg %r4,32(%r7)
  brasl %r14,dlvsym@PLT
  ltgr %r1,%r2
  jz missing
  lghi %r2,1
  basr %r14,%r1
  j exit
fail:
  lghi %r2,21
  j exit
handlefail:
  lghi %r2,23
  j exit
missing:
  lghi %r2,92
exit:
  lghi %r1,1
  svc 0
.section .rodata
name: .asciz "zlibVersion"
expected: .asciz "1.3.1"
bound: .asciz "compressBound"
.section .note.GNU-stack,"",@progbits
