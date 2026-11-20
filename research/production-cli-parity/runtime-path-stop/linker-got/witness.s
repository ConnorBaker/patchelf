.text
.global designated_word
.type designated_word,%function
designated_word:
  adrp x0, _GLOBAL_OFFSET_TABLE_
  ldr x0, [x0, #:lo12:_GLOBAL_OFFSET_TABLE_]
  ret
.global literal_word
.type literal_word,%function
literal_word:
  adrp x0, decoy
  ldr x0, [x0, #:lo12:decoy]
  ret
.data
.balign 8
.type decoy,%object
.size decoy,8
decoy:
  .xword 0
.section .note.GNU-stack,"",%progbits
