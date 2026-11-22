.section .note.nixos.ldcache,"a",%note
.balign 4
.long 6
.long descEnd-descStart
.long 0x63a86cb6
.asciz "NixOS"
.balign 4
descStart:
.asciz "libunused.so"
.ascii "=/nix/store/"
.global octet
.type octet,%object
octet:
.ascii "0123456789abcdfghijklmnpqrsvwxyz"
.size octet,1
.asciz "-old/lib/libunused.so"
descEnd:
.balign 4
