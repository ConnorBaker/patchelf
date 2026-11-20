.text
.global _start
_start:
 mov oldcell,%ebx
 add $42,%ebx
 mov $1,%eax
 int $0x80
