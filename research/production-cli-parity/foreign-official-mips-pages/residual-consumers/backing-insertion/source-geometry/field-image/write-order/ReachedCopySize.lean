import Lean

theorem reachedCopySize (src staged : ByteArray) (pos len stride stop i : Nat)
    (room : pos + len ≤ src.size) (same : staged.size = src.size)
    (spare : stop + 1 < len / stride) (index : i < stop) :
    (src.copySlice (pos+i*stride) staged (pos+(i+1)*stride) stride).size = staged.size := by
  have bounds := Nat.le_trans (Nat.mul_le_mul_right stride (show i+2 ≤ len/stride by omega))
    (Nat.div_mul_le_self len stride)
  simp only [Nat.succ_mul] at bounds ⊢
  simp only [ByteArray.copySlice_eq_append, ByteArray.size_data, ByteArray.size_append, ByteArray.size_extract]
  omega

#print axioms reachedCopySize
