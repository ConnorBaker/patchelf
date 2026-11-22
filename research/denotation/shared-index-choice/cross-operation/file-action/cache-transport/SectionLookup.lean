import Patchelf.Elf.PackageObjectReads
import Init.Data.Array.Erase

open Patchelf.Elf.ClassView

namespace CacheTransport

/-- Look up immutable section identities while retaining the subscriber's symbol-row selector. -/
def lookup (sections : Array α) (ids : List ObjectId) :=
  ids.map fun (t, r) => (sections[t]?, r)

/-- Erasing a declared section transports every surviving occurrence in subscription order. -/
theorem lookup_after_erasure (sections : Array α) {removed : Nat} (present : removed < sections.size)
    (ids : List ObjectId) (survives : ∀ id ∈ ids, id.1 ≠ removed) :
    ∃ moved, afterSectionErasure removed ids = .ok moved ∧
      lookup (sections.eraseIdx removed) moved = lookup sections ids := by
  induction ids with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons id ids ih =>
    obtain ⟨t, r⟩ := id
    have keep := survives (t,r) List.mem_cons_self
    obtain ⟨tail, run, same⟩ := ih (fun x hx => survives x (List.mem_cons_of_mem _ hx))
    let j := if t < removed then t else t - 1
    have coordinate : (sections.eraseIdx removed)[j]? = sections[t]? := by
      dsimp [j]
      split
      · exact Array.getElem?_eraseIdx_of_lt present ‹_›
      · have lt : removed < t := by grind
        rw [Array.getElem?_eraseIdx_of_ge present (show removed ≤ t - 1 by omega)]
        congr 1
        omega
    refine ⟨(j,r) :: tail, ?_, ?_⟩
    · simpa [afterSectionErasure, List.mapM_cons, need, keep, j, bind, Except.bind,
        pure, Except.pure] using congrArg (Except.map ((j,r) :: ·)) run
    · simpa only [lookup, List.map_cons, coordinate] using congrArg (((sections[t]?,r)) :: ·) same

end CacheTransport
