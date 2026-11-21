import Scrub
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth
def untouched (a : Span) (reads : List Span) (i : Nat) :=
  i<a.pos ∨ a.pos+a.len≤i ∨ reads.any (·.overlaps ⟨i,1⟩)=true
private theorem eraseLoop (a : Span) (reads : List Span) (src : ByteArray)
    (xs : List Nat) (b : ByteArray) (size : b.size=src.size)
    (old : ∀ i, untouched a reads i → b[i]?=src[i]?)
    (inside : ∀ i ∈ xs, a.pos≤i ∧ i<a.pos+a.len) :
    let write := fun (i : Nat) (buf : ByteArray) => if reads.any (·.overlaps ⟨i,1⟩)
      then pure (.yield buf) else (pure (.yield (buf.set! i 0)) : Except String (ForInStep ByteArray))
    ∃ clean, forIn xs b write=.ok clean ∧ clean.size=src.size ∧ ∀ i, untouched a reads i → clean[i]?=src[i]? := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl,size,old⟩
  | cons i xs ih =>
    simp only [List.forIn_cons]
    have tail := fun j (h : j∈xs) => inside j (by simp [h])
    by_cases kept : reads.any (·.overlaps ⟨i,1⟩)=true
    · simp only [kept,ite_true,pure_bind]
      exact ih b size old tail
    · simp only [if_neg kept,pure_bind]
      apply ih (b.set! i 0) _ _ tail
      · calc (b.set! i 0).size = b.size := by cases b; simp [ByteArray.set!,ByteArray.size]
           _ = src.size := size
      · intro j hj
        have distinct : i≠j := by
          intro same
          subst j
          have h := inside i (by simp)
          rcases hj with h1|h2|h3 <;> first | omega | exact kept h3
        rw [←old j hj]
        cases b with | mk data =>
          change (data.set! i 0)[j]?=data[j]?
          simp [distinct]
theorem scrubRights (pre : preflight v src=.ok (a,reads)) :
    ∃ clean, mipsPathSource v src false=.ok clean ∧ clean.size=src.size ∧
      ∀ i, untouched a reads i → clean[i]?=src[i]? := by
  rw [scrub_requires,pre]
  change ∃ clean, erase src a reads=.ok clean ∧ _
  let xs := List.range' a.pos ([a.pos:a.pos+a.len].size)
  have h := eraseLoop a reads src xs src rfl (fun _ _ => rfl) (by
    intro i mem
    obtain ⟨k,hk,eq⟩ := List.mem_range'.mp mem
    have h : k<a.len := by simpa [Std.Legacy.Range.size] using hk
    simp only [Nat.one_mul] at eq; omega)
  obtain ⟨clean,res,size,rights⟩ := h
  refine ⟨clean,?_,size,rights⟩
  let write := fun (i : Nat) (buf : ByteArray) => if reads.any (·.overlaps ⟨i,1⟩) then pure (.yield buf) else (pure (.yield (buf.set! i 0)) : Except String (ForInStep ByteArray))
  change (forIn [a.pos:a.pos+a.len] src write >>= pure)=.ok clean
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact congrArg (fun r : Except String ByteArray => r >>= pure) res
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.scrubRights
