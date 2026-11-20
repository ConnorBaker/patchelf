import Patchelf.Elf.ObservableCombinators
 theorem kernel_or_and (x y : UInt64) : (x ||| y) &&& y = y := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
  apply BitVec.eq_of_getElem_eq
  intro i h
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl
#print axioms kernel_or_and
