.text
.globl __start
__start:
  lui $t0, 0x40
  lw $t1, 84($t0)
  li $a0, 7
  xori $t1, $t1, 2
  sltiu $t1, $t1, 1
  addu $a0, $a0, $t1
  li $v0, 4001
  syscall
