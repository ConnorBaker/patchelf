.text
.global read_marker
.type read_marker,%function
read_marker:
 adrp x0, marker
 ldr x0, [x0, :lo12:marker]
 ret
.section .note.GNU-stack,"",%progbits
.text
.global read_root
.type read_root,%function
read_root:
 adrp x0, _GLOBAL_OFFSET_TABLE_
 ldr x0, [x0, :lo12:_GLOBAL_OFFSET_TABLE_]
 ret
