# O32 observer for the fixed-address archived package. The package's only
# fortified call prints a trusted literal with one int. Reuse the running
# libc's vprintf, spilling the two variadic argument registers to their
# caller-provided argument slots so vprintf gets an O32 va_list.
.set noreorder
.abicalls
.text
.globl __printf_chk
.type __printf_chk,@function
.ent __printf_chk
__printf_chk:
  .cpload $t9
  sw $a2,8($sp)
  sw $a3,12($sp)
  move $a0,$a1
  addiu $a1,$sp,8
  lw $t9,%call16(vprintf)($gp)
  jr $t9
   nop
.end __printf_chk

# At DSO initialization all loader debugger writes are complete. Return
# each of the three cells and the r_version it points at through stderr.
# The DYNAMIC tail edit can put a small ELF tag in the old RX padding word.
.globl witness_cells
.type witness_cells,@function
.ent witness_cells
witness_cells:
  lui $t0,0x42
  lw $t1,0x10($t0)
  lw $t2,0x14($t0)
  lui $t0,0x40
  lw $t3,0x7d8($t0)
  move $t4,$zero
  beq $t1,$zero,1f
   move $t5,$zero
  lw $t4,0($t1)
1:
  beq $t2,$zero,2f
   move $t6,$zero
  lw $t5,0($t2)
2:
  srl $t0,$t3,16
  beq $t0,$zero,3f
   nop
  lw $t6,0($t3)
3:
  addiu $sp,$sp,-24
  sw $t1,0($sp)
  sw $t2,4($sp)
  sw $t3,8($sp)
  sw $t4,12($sp)
  sw $t5,16($sp)
  sw $t6,20($sp)
  addiu $v0,$zero,4004  # O32 write(2, frame, 24)
  addiu $a0,$zero,2
  move $a1,$sp
  addiu $a2,$zero,24
  syscall
  jr $ra
   addiu $sp,$sp,24
.end witness_cells
