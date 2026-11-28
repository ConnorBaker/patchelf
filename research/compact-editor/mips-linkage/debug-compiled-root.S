.set noreorder
.section .observer,"ax",@progbits
.globl observe
observe:
  # Retain main's original stack and GP setup, and its GOT call to foo.
  sw $ra,28($sp)
  lw $t9,-32732($gp)
  jalr $t9
   nop
  lui $t0,%hi(_DYNAMIC)
  addiu $t0,$t0,%lo(_DYNAMIC)
  # Return bit 6 if the original relative-operand byte changed.
  lbu $t3,124($t0)
  xori $t3,$t3,124
  sltu $t3,$zero,$t3
  addu $t4,$zero,$zero
  addiu $t1,$zero,21
  # Return the first active DEBUG ordinal plus one, or zero if absent.
1: lw $t2,0($t0)
  beq $t2,$zero,2f
   addu $v0,$zero,$zero
  addiu $t4,$t4,1
  bne $t2,$t1,1b
   addiu $t0,$t0,8
  addu $v0,$t4,$zero
2: sll $t3,$t3,6
  or $v0,$v0,$t3
  lw $ra,28($sp)
  jr $ra
   addiu $sp,$sp,32
