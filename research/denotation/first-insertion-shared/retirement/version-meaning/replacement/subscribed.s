.section .subscribed,"aw",%progbits
.global subscribed_tag
.type subscribed_tag,%object
subscribed_tag:
.xword 24
.size subscribed_tag,.-subscribed_tag
.xword 0
.section .note.GNU-stack,"",%progbits
