.text
.global _start
_start:
 call readword@plt
 add $42,%eax
 mov %eax,%ebx
 mov $1,%eax
 int $0x80
