import TrailerFrame
open Patchelf.Elf
namespace Patchelf.Research.TrailerFrame

private theorem scan_loop (xs : List Nat) (test : Nat → Bool) :
    (forIn xs (MProd.mk (none : Option Bool) PUnit.unit) (fun i _ =>
      if test i then pure (.done ⟨some true,PUnit.unit⟩)
      else pure (.yield ⟨none,PUnit.unit⟩)) : Id _) =
    MProd.mk (if xs.any test then some true else none) PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x
    · simpa only [List.forIn_cons,h,List.any_cons,Bool.false_or,Bool.false_eq_true,↓reduceIte,pure_bind] using ih
    · simp only [List.forIn_cons,h,List.any_cons,Bool.true_or,↓reduceIte,pure_bind]
      rfl

theorem hasData_iff : FileTrailer.hasData bytes r = true ↔
    ∃ i, r.start ≤ i ∧ i < r.stop ∧ bytes[i]! ≠ 0 := by
  unfold FileTrailer.hasData
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (match (forIn (List.range' r.start [r.start:r.stop].size)
    (MProd.mk (none : Option Bool) PUnit.unit) (fun i _ =>
      if (bytes[i]! != 0) then pure (.done ⟨some true,PUnit.unit⟩)
      else pure (.yield ⟨none,PUnit.unit⟩)) : Id _).fst with
      | none => false | some a => a) = true ↔ _
  rw [scan_loop]
  have decode (b : Bool) : (match (if b then some true else none) with
      | none => false | some a => a) = b := by cases b <;> rfl
  rw [decode]
  simp only [List.any_eq_true,List.mem_range',bne_iff_ne]
  simp only [Std.Legacy.Range.size,Nat.div_one]
  constructor
  · rintro ⟨x,⟨i,hi,rfl⟩,nonzero⟩
    exact ⟨r.start+i,by omega,by omega,by simpa using nonzero⟩
  · rintro ⟨i,lo,hi,nonzero⟩
    exact ⟨i,⟨i-r.start,by omega,by omega⟩,nonzero⟩
end Patchelf.Research.TrailerFrame
