import StringReads
namespace Patchelf.Research.VerdefPath
open Elf ClassView

private def seenBoundary (bytes : ByteArray) (limit pos : Nat) :=
  pos ≤ limit ∧ (pos = 0 ∨ bytes[pos-1]? = some 0)

theorem selected_boundary (bytes : ByteArray) (start : Nat) :
    occurrenceStart bytes start ≤ start ∧
    (occurrenceStart bytes start = 0 ∨ bytes[occurrenceStart bytes start-1]? = some 0) := by
  change seenBoundary bytes start (occurrenceStart bytes start)
  let step := fun (i k : Nat) => if bytes[i]? == some 0 then
    (pure (.yield (i+1)) : Id (ForInStep Nat)) else pure (.yield k)
  change seenBoundary bytes start (Id.run (forIn [:start] 0 step))
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have loop (xs : List Nat) (within : ∀ j ∈ xs, j < start) (k : Nat) (initial : seenBoundary bytes start k) :
      seenBoundary bytes start (Id.run (forIn xs k step)) := by
    induction xs generalizing k with
    | nil => exact initial
    | cons i xs next =>
      rw [List.forIn_cons]
      have tail := fun j hj => within j (List.mem_cons_of_mem i hj)
      by_cases eq : bytes[i]? = some 0
      · have bound : i+1 ≤ start := within _ (by simp)
        simpa [step,eq] using
          next tail (i+1) ⟨bound,Or.inr (by simpa)⟩
      · simpa [step,eq] using next tail k initial
  exact loop (List.range' 0 (Std.Legacy.Range.size [:start]) 1)
    (fun j hj => by simpa [Std.Legacy.Range.size] using hj) 0 ⟨by omega,Or.inl rfl⟩

/-- The production occurrence test on a name *offset* protects the whole
    first-NUL string. An earlier start lies before the terminating NUL that
    established this occurrence's boundary. -/
theorem outside_string {pool name : ByteArray} {off start stop : Nat}
    (found : (StringTable.mk pool).lookup off = some name)
    (outside : ¬ (occurrenceStart pool start ≤ off ∧ off ≤ stop)) :
    off+name.size < start ∨ stop < off := by
  by_cases right : stop < off
  · exact Or.inr right
  · left
    obtain ⟨bound,zero|previous⟩ := selected_boundary pool start
    · omega
    have before : off < occurrenceStart pool start := by omega
    apply Nat.lt_of_not_ge
    intro len
    obtain ⟨_,_,_,nz⟩ := lookup_support found
    exact nz _ (by omega) (by omega) previous

end Patchelf.Research.VerdefPath
