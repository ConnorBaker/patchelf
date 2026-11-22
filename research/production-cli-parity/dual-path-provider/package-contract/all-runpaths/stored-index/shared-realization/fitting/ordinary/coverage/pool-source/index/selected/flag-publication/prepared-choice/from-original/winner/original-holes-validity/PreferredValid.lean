import Stages
import Repair
import RestoreStored
open Patchelf Elf ClassView CLI Moved.Publication
namespace WinningValidity
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] validateBytes parse pathNameSource ordinaryPathBody
  PathOccurrences.check PathOccurrences.repairVersion PathOccurrences.checkOrRepair

private theorem bindOK {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
    ∃ a, x=.ok a ∧ f a=.ok b := by cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

private theorem sameOutput (h : PathOccurrences.check src s raw force body=.ok out) : out=body := by
  unfold PathOccurrences.check at h
  obtain ⟨_ | t,_,h⟩ := bindOK h
  · cases h
  · dsimp only at h
    split at h <;> (repeat obtain ⟨_,_,h⟩ := bindOK h) <;> exact (Except.ok.inj h).symm

private theorem repaired (h : PathOccurrences.checkOrRepair src s raw force body=.ok out) :
    out=body ∨ validateBytes out=.ok () := by
  unfold PathOccurrences.checkOrRepair at h
  split at h
  · cases h; exact .inl (sameOutput ‹_›)
  · split at h
    · cases h
      right
      have fixed := ‹PathOccurrences.repairVersion src s raw force body = .ok out›
      unfold PathOccurrences.repairVersion at fixed
      apply repairReturns (P := fun x => validateBytes x = .ok ()) _ fixed
      intro input result g
      obtain ⟨z,_,g⟩ := bindOK g
      obtain ⟨_,success,g⟩ := bindOK g
      cases g
      cases v : validateBytes result with
      | ok u => cases u; rfl
      | error => rw [v] at success; cases success
    · cases h

abbrev ValidOrSame (src o : ByteArray) := o=src ∨ validateBytes o=.ok ()

private theorem bindEnsures {m : IO α} {f : α → IO β} {P Q}
    (first : Ensures m P) (next : ∀ x, P x → Ensures (f x) Q) : Ensures (m >>= f) Q := by
  intro w u y h
  change EST.bind m f w = _ at h
  cases e : m w <;> simp only [EST.bind,e] at h
  · exact next _ (first _ _ _ e) _ _ _ h
  · contradiction

theorem preferred (input : ordinaryPathInput a src=pure pe)
    (mode : a.has "--no-clobber-old-sections"=false) (keep : a.has "--remove-rpath"=false)
    (original : pathNameSource src=.ok (some s))
    (holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty=true) :
    Ensures (preferredPathOutput a cfg src) (ValidOrSame src) := by
  cases chosen : storedMode? src ((a.pathValue "--set-rpath").getD {}) pe.elf cfg.forceRpath with
  | some body =>
    obtain ⟨runs,valid,_⟩ := StoredPolicy.preferred (opts:=cfg) input mode chosen original (fun _ => Or.inl holes)
    rw [runs]
    apply pureP
    exact valid.imp_right (by cases validateBytes body <;> simp [Except.isOk,Except.toBool])
  | none =>
    unfold preferredPathOutput
    have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
    simp only [input,left,mode,chosen,Bool.not_false,if_true,original,IO.ofExcept]
    refine bindEnsures (f := fun body => IO.ofExcept (PathOccurrences.checkOrRepair src s ((a.pathValue "--set-rpath").getD {}) cfg.forceRpath body)) (Q := ValidOrSame src) (ordinary a keep cfg src true pe) ?_
    intro body valid w u y h
    change IO.ofExcept (PathOccurrences.checkOrRepair _ _ _ _ _) w = _ at h
    cases g : PathOccurrences.checkOrRepair src s ((a.pathValue "--set-rpath").getD {}) cfg.forceRpath body with
    | error => rw [g] at h; cases h
    | ok x =>
      rw [g] at h
      cases h
      exact (repaired g).elim (fun e => e ▸ valid) Or.inr
end WinningValidity
