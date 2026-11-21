import SinglePermit
import HeaderPermit
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck.SinglePermit

theorem from_source (r : ModeVirtual.HeaderSource src []) (read : ModeVirtual.header src []=.ok r)
    (safe : code=src[7]! ∨ (!r.model.pht.overlaps ⟨7,1⟩ && !r.model.sht.overlaps ⟨7,1⟩ &&
      r.model.exclusive ⟨7,1⟩)=true) : (resource src code).isOk=true := by
  simp only [resource,read,bind,Except.bind]
  split
  · rfl
  · rename_i h
    exfalso
    apply h
    exact safe.imp_left fun e => e.trans (getElem!_pos src 7 _)

theorem included (r : Resource src code) (old : OsAbiCheck.resource src code=.ok r)
    (second : (permitted r).isOk=true) : (resource src code).isOk=true := by
  have safe : (!r.v.pht.overlaps ⟨7,1⟩ && !r.v.sht.overlaps ⟨7,1⟩ && r.v.exclusive ⟨7,1⟩)=true := by
    unfold permitted at second
    split at second
    · assumption
    · contradiction
  cases seen : ModeVirtual.header src [] with
  | error e => simp [OsAbiCheck.resource,seen,bind,Except.bind] at old
  | ok hdr =>
    have key : r.r=hdr := by
      simp only [OsAbiCheck.resource,seen,bind,Except.bind] at old
      repeat' split at old
      all_goals first | contradiction | cases old; rfl
    apply from_source hdr seen
    exact .inr (key ▸ safe)
end OsAbiCheck.SinglePermit
#print axioms OsAbiCheck.SinglePermit.included
