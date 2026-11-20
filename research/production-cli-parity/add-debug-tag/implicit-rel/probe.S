.text
.global readword
.type readword,@function
readword:
 call 1f
1: pop %ecx
 addl $_DYNAMIC-1b,%ecx
 movl 0x12345678(%ecx),%eax
 subl %ecx,%eax
 addl $0x23456789,%eax
 cmpl $255,%eax
 jbe 2f
 mov $99,%eax
2:
 ret
.data
.long readword_local
readword_local: .byte 9
