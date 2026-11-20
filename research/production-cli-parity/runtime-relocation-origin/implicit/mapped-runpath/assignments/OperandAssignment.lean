import Patchelf.Elf.ClassPathSlot

namespace Patchelf.Elf.ClassView
theorem operand_read (src : ByteArray) (ws : StoredNeeded.Words) (sites : Array InitialWord)
    (licensed : StoredNeeded.Licensed src ws
      ((sites.flatten.filterMap id).toList.map fun offset => (⟨offset,1⟩ : Span)))
    (word : InitialWord) (member : word ∈ sites) :
    word.read (StoredNeeded.emit src ws) = word.read src := by
  unfold InitialWord.read
  rw [← Array.foldr_attach, ← Array.foldr_attach (xs := word)]
  apply congrArg (fun f => word.attach.foldr f 0)
  funext x high
  obtain ⟨off, h⟩ := x
  cases off with
  | none => rfl
  | some i =>
    have inFrame : (⟨i,1⟩ : Span) ∈
        (sites.flatten.filterMap id).toList.map (fun off => (⟨off,1⟩ : Span)) := by
      apply List.mem_map.mpr
      refine ⟨i, ?_, rfl⟩
      apply Array.mem_toList_iff.mpr
      exact Array.mem_filterMap.mpr ⟨some i,Array.mem_flatten_of_mem member h,rfl⟩
    have fit := (licensed.2 _ inFrame).1
    change i + 1 ≤ src.size at fit
    have tfit : i+1 ≤ (StoredNeeded.emit src ws).size := by simpa only [StoredNeeded.emit_size] using fit
    have spanEq := StoredNeeded.emit_read licensed inFrame
    change (StoredNeeded.emit src ws).extract i (i+1) = src.extract i (i+1) at spanEq
    have same := (ByteArray.extract_eq_extract_iff_getElem tfit fit).1 spanEq 0 (by decide)
    simp only [Nat.add_zero] at same
    have bound : i < src.size := by omega
    simp [getElem?_pos, bound, StoredNeeded.emit_size, same]
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.operand_read
