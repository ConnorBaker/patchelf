.text
.global readcell
.type readcell,@function
readcell:
 call 1f
1: pop %eax
 addl $_GLOBAL_OFFSET_TABLE_+[.-1b], %eax
 mov oldcell@GOT(%eax),%eax
 mov (%eax),%eax
 ret
