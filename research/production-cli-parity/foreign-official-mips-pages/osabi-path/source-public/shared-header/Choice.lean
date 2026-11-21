import HeaderPermit
import SinglePermit
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck
/-- Existing successful decisions select the same header and the same parsed resource. -/
theorem single_same (old : resource src code=.ok r) (ok : permitted r=.ok ⟨h⟩) :
    SinglePermit.resource src code=.ok ⟨r,h⟩ := by
  have safe : (!r.v.pht.overlaps ⟨7,1⟩ && !r.v.sht.overlaps ⟨7,1⟩ && r.v.exclusive ⟨7,1⟩)=true := by
    unfold permitted at ok
    split at ok
    · assumption
    · contradiction
  cases seen : ModeVirtual.header src [] with
  | error e => simp [resource,seen,bind,Except.bind] at old
  | ok hdr =>
    have same : r.r=hdr := by
      simp only [resource,seen,bind,Except.bind] at old
      repeat' split at old
      all_goals first | contradiction | cases old; rfl
    cases same
    simp only [SinglePermit.resource,seen,bind,Except.bind]
    split
    · cases r; rfl
    · rename_i no; exact False.elim (no (Or.inr safe))
end OsAbiCheck
