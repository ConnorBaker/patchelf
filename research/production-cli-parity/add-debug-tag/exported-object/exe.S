.text
.global _start
_start:
 call readcell@plt
 test %eax,%eax
 setne %bl
 movzbl %bl,%ebx
 add $42,%ebx
 mov $1,%eax
 int $0x80
.data
.global oldcell
.type oldcell,@object
.size oldcell,4
oldcell: .long 0
