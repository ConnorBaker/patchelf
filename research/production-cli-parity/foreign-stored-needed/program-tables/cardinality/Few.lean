import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView
namespace NoteCardinality

/-- This is the production NOTE walker's actual resident-LOAD predicate for
    one elected NOTE, including both address and extent comparisons. -/
theorem noCover {n i : Nat} (p : Nat → Slot → Nat)
    (few : n < 2) (reached : i < n) (note : p i .kind = 4) :
    ((List.range n).any fun j =>
      let ld := p j
      ld .kind == 1 && ld .address ≤ p i .address &&
        p i .address+p i .memorySize ≤ ld .address+ld .memorySize) = false := by
  have one : n = 1 := by omega
  have zero : i = 0 := by omega
  subst n i
  simp [List.range_succ,note]

/-- Coordinates and layer validity are separate. The new reached cache
    observation is empty for every possible header byte interpretation. -/
theorem actual {v : View} {size : Nat} {p : Nat → Slot → Nat} (few : v.segments.size < 2) :
    runtimeNoteAreas v size p = .ok [] := by
  simp [runtimeNoteAreas,few,pure,Except.pure]

#print axioms noCover
#print axioms actual
end NoteCardinality
