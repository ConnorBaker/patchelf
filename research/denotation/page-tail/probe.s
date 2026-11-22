.global _start
.text
_start:
  adrp x1, sampled
  ldrb w0, [x1, :lo12:sampled]
  mov x8, #93
  svc #0

.section .bss,"aw",%nobits
.global sampled
.type sampled, %object
sampled: .skip 1
.size sampled, . - sampled
