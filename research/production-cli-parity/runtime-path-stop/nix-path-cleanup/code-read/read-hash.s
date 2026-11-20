.text
.global read_hash
.type read_hash,%function
read_hash:
  adr x1, reference
  ldrb w0,[x1,w0,uxtw]
  ret
.hidden reference
.section .note.GNU-stack,"",%progbits
