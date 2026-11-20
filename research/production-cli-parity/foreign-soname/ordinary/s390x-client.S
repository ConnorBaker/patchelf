.text
.globl _start
.type _start,@function
_start:
  aghi %r15,-160
  brasl %r14,zlibVersion@PLT
  larl %r3,expected
  clc 0(6,%r2),0(%r3)
  jne failed
  lghi %r2,0
  j done
failed:
  lghi %r2,73
done:
  lghi %r1,1
  svc 0
.section .rodata
expected:
  .asciz "1.3.1"
.section .note.GNU-stack,"",@progbits
