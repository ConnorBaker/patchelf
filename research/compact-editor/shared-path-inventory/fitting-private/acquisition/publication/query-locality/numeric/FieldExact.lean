import Editor.AreaQuery
open Editor Header Acquisition
namespace Fit.Local
private theorem word_window (src : ByteArray) (p w : Nat) (ok : p+w≤src.size) (be : Bool) :
    Header.word src p w be = Header.word (src.extract p (p+w)) 0 w be := by
  have sz : (src.extract p (p+w)).size = w := by simp [ByteArray.size_extract,Nat.min_eq_left ok]
  simp [Header.word,sz,Nat.not_lt_of_ge ok]
  rw [← List.foldl_attach (l := List.range' 0 w), ← List.foldl_attach (l := List.range' 0 w) (f := fun acc i => acc*256+(src.extract p (p+w))[if be = true then i else w-1-i]!.toNat)]
  congr 2
  funext _ i
  have hi := (List.mem_range'_1.mp i.property).2
  let k := if be then i.val else w-1-i.val
  have hk : k < w := by dsimp [k]; split <;> omega
  change _ + src[p+k]!.toNat = _ + (src.extract p (p+w))[k]!.toNat
  rw [getElem!_pos src (p+k) (by omega),getElem!_pos _ k (by omega),ByteArray.getElem_extract]

/-- Slicing a positive-width request preserves exactly the ordinary decoder's
    success value or its original truncation error. -/
theorem fieldExact (f : Format) (b : ByteArray) (p w : Nat) (positive : 0 < w) :
    (field f p w).run.run b = f.read b p w := by
  have run : (field f p w).run.run b = f.read (b.extract p (p+w)) 0 w := by
    simp only [field,fetch,Bind.bind,ExceptT.bind,ExceptT.mk,ExceptT.bindCont,ExceptT.run,
      Query.bind,Query.run,Area.bytes,Area.stop]
    cases f.read (b.extract p (p+w)) 0 w <;> rfl
  rw [run]
  change Header.word (b.extract p (p+w)) 0 w f.big = Header.word b p w f.big
  by_cases h : p+w ≤ b.size
  · exact (word_window b p w h f.big).symm
  · have small : (b.extract p (p+w)).size < w := by simp [ByteArray.size_extract]; omega
    have bad : 0+w > (b.extract p (p+w)).size := by simpa using small
    unfold Header.word
    simp only [ite_eq_left bad, ite_eq_left (Nat.lt_of_not_ge h)]
    rfl
end Fit.Local
