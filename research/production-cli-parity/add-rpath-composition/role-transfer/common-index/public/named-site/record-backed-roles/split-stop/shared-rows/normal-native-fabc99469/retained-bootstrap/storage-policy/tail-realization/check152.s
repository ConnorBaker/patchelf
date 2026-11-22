.text
.global _start
.type _start,%function
_start:
 adrp x1,__ehdr_start
 add x1,x1,:lo12:__ehdr_start
 ldrb w0,[x1,#152]
 mov x8,#93
 svc #0
.size _start,.-_start
