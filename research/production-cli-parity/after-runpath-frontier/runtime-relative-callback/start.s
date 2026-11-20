.text
.global _start
_start:
  adrp x1, callback
  ldr x1, [x1, :lo12:callback]
  blr x1
  mov x8, #93
  svc #0
.global provider_a
provider_a:
  mov x0,#35
  ret
.global provider_b
provider_b:
  mov x0,#88
  ret
.data
.balign 8
callback:
.quad provider_a
.section .other_rows,"a",@progbits
.balign 8
.space 24
.section .note.GNU-stack,"",@progbits
