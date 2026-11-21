import OldRole
import FitEquation
import PrioritySelection
open Patchelf.Elf ClassView StoredNeeded CacheProtected ClassView.NeededRoleRows
namespace EarlierSource
private theorem finish_only (h : fittedFinish info needed out pos text = .ok b) : out = b := by
  unfold fittedFinish at h
  obtain ⟨v,_,h⟩ := bind_ok h
  obtain ⟨value,_,h⟩ := bind_ok h
  obtain ⟨roles,_,h⟩ := bind_ok h
  obtain ⟨u,_,h⟩ := bind_ok h
  split at h
  · obtain ⟨defs,_,h⟩ := bind_ok h
    obtain ⟨u,_,h⟩ := bind_ok h
    exact Except.ok.inj h
  · exact Except.ok.inj h

private theorem failBind (error : String) (k : α → Except String β) : (Except.error error >>= k) = .error error := rfl


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000 in
def fitWords (src old text : ByteArray) (page : Nat) : Except String
    {ws : Words // ∀ out, replaceSlot src text false page (some old) = .ok out → out = emit src ws} := do
  let ⟨state,st⟩ ← record (fittedSource src text false page (some old))
  let some info := state | throw "no fitted replacement input"
  let a ← admit info src old text []
  let want := info.roles.map (fun rs => replacedStrings rs 1 (some old) text)
  let ⟨bad⟩ ← MixedStorage.mismatchedRole src text info want
  let ⟨val⟩ ← needProof (info.writable = true ∧ info.oldTag = 1 ∧ StringTable.findNullFrom text 0 0 = none)
    "outside in-place, distinct mapped name profile"
  return ⟨a.words,by
    intro out hit
    rw [replaceSlot_stage,st] at hit
    change fittedBody src text page (some old) info = .ok out at hit
    obtain ⟨share,alt,tag,_⟩ := a.branches
    obtain ⟨wr,fromTag,plain⟩ := val
    unfold fittedBody at hit
    simp only [share,alt,tag,wr,fromTag,Bool.false_eq_true,ite_false,ite_true,beq_self_eq_true] at hit
    obtain ⟨tables,raw,hit⟩ := CacheProtected.bind_ok hit
    rcases tables with ⟨fmt,tables⟩
    have frame := a.sites
    unfold fitReads at frame
    rw [raw] at frame
    have frEq := Except.ok.inj frame
    have origins := a.roles
    unfold fitOrigins at origins
    rw [if_neg (by simp [a.mapped])] at origins
    simp only [a.mapped,Bool.false_eq_true,ite_false,origins,NeededReplacement.okBind,frEq,
      Option.isSome_some,Bool.or_true,ite_true,Bool.and_true,Bool.true_and] at hit
    have chosen := storedPathIndices_only _ _ _ _ _ _ _ _ _ _ _ _ _ a.assign
    have mismatch : ((info.v.stringRoles (rewritePathRange src info.window.pos (info.window.pos+info.old.size) text)).toOption ==
      some (info.roles.map (fun rows => replacedStrings rows 1 (some old) text))) = false := by simpa only [bne,Bool.not_eq_true'] using bad
    split at hit <;> simp only [requestedCString,plain,pure_bind,mismatch,Bool.false_eq_true,ite_false] at hit
    all_goals rcases chosen with ⟨e,fail⟩ | good
    all_goals first | (rw [fail] at hit; cases hit) | (rw [good] at hit; simp only [Bool.false_and,Bool.false_eq_true,ite_false,NeededReplacement.okBind] at hit; exact (finish_only hit).symm)⟩
end EarlierSource
