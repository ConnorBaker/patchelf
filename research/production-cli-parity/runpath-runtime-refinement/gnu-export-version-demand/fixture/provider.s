.text
.globl answer
.type answer,@function
answer: movl $35,%eax
ret
.globl other
.type other,@function
other: movl $88,%eax
ret
