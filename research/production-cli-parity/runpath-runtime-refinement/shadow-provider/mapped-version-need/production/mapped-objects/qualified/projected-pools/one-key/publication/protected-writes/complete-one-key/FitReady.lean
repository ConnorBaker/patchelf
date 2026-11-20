import FitEffect
import FitEquation
namespace Patchelf.Elf.CacheProtected
open ClassView NeededRoleRows

def fittedReady (src old text : ByteArray) (ss : List Span) (page : Nat) :
    Except String (PLift (∀cand, replaceSlot src text false page (some old) = .ok cand → Frame ss src cand)) := do
  let ⟨state,eq⟩ ← record (fittedSource src text false page (some old))
  match state with
  | none =>
    return ⟨fun cand hit => by rw [replaceSlot_stage,eq] at hit; cases hit; exact Frame.refl⟩
  | some st =>
    let a ← admit st src old text ss
    return ⟨fun cand hit => by rw [replaceSlot_stage,eq] at hit; exact fit_effect a hit⟩
end Patchelf.Elf.CacheProtected
