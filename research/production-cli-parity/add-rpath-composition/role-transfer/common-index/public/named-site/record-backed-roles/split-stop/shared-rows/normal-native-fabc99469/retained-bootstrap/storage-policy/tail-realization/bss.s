.text
.global _start
.type _start,%function
_start:
 adrp x1,watched
 add x1,x1,:lo12:watched
 ldrb w0,[x1,#28]
 add w0,w0,#43
 mov x8,#93
 svc #0
.size _start,.-_start
.bss
.balign 8
watched: .skip 4096
