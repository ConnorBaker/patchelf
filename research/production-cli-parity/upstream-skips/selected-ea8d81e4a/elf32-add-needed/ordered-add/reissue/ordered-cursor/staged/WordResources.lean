import CursorRoles
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CompiledDependencies
theorem loops (a : Array α) (z : β) (k l : α → β → Except String (ForInStep β))
    (each : ∀ x ∈ a, ∀ y, k x y=l x y) : forIn a z k=forIn a z l :=
  Array.forIn'_congr rfl rfl (fun x h y => each x h y)

theorem constantLoop (a : Array α) (z : β) (k : α → β → Except String (ForInStep β))
    (each : ∀ x ∈ a, ∀ y, k x y=.ok (.yield y)) : forIn a z k=.ok z := by
  rw [loops a z k (fun _ y => .ok (.yield y)) each, ←Array.forIn_toList]
  generalize a.toList=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons]; exact ih

theorem rows_eq (src mid : ByteArray) (f : Format) (t : DynamicRows.Table) (keep : (Nat × Nat) → Except String Bool)
    (frame : ∀ i ≤ t.rows.size, (Span.mk (t.span.pos+i*f.dynamic.size) f.dynamic.size).bytes mid =
      (Span.mk (t.span.pos+i*f.dynamic.size) f.dynamic.size).bytes src) :
    DynamicRows.assignments mid f t keep=DynamicRows.assignments src f t keep := by
  unfold DynamicRows.assignments
  dsimp only
  rw [frame _ (Nat.le_refl _)]
  apply congrArg (fun z => z >>= _)
  apply loops
  intro x h y
  obtain ⟨r,i⟩ := x
  have bound : i < t.rows.size := by simpa using Array.snd_lt_of_mem_zipIdx h
  rw [frame i (by omega)]

theorem licenseAfter (src : ByteArray) (ws extra : Words) (reads : List Span)
    (license : Licensed src extra reads)
    (same : ∀ w ∈ extra, w.1.bytes (emit src ws)=w.1.bytes src) : Licensed (emit src ws) extra reads := by
  refine ⟨by simpa only [emit_size] using license.1,?_⟩
  intro s hs
  obtain ⟨fit,values⟩ := license.2 s hs
  refine ⟨by simpa only [emit_size] using fit,?_⟩
  intro w hw j lo hi
  obtain ⟨bnd,sz,_⟩ := license.1 w hw
  have inside : w.1.pos+j.val < src.size := by omega
  have saved := (ByteArray.extract_eq_extract_iff_getElem (by simpa only [emit_size] using bnd) bnd).1 (same w hw)
  simpa [getElem?_def,inside,emit_size,saved j.val (by omega)] using values w hw j lo hi

end CompiledDependencies
