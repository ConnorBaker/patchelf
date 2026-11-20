.text
.global _start
_start:
  call 1f
1:pop %ecx
  lea provider_a-1b(%ecx),%edx
  mov callback_a-1b(%ecx),%eax
  cmp %edx,%eax
  je 2f
  mov callback_b-1b(%ecx),%eax
2:call *%eax
  mov %eax,%ebx
  mov $1,%eax
  int $0x80
provider_a:
  mov $35,%eax
  ret
provider_b:
  mov $88,%eax
  ret
.data
.balign 4
callback_a:
.long provider_a
callback_b:
.long 0
.section .other_rows,"a",@progbits
.balign 4
.space 8
.section .note.GNU-stack,"",@progbits
