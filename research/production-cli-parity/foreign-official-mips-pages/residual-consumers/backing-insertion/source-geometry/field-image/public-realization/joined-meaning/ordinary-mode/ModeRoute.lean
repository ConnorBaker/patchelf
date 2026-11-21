import ModeEarly
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth.Outer
set_option linter.unusedSimpArgs false
private theorem okBind (a : α) (f : α → Except String β) : (Except.ok a >>= f)=f a := rfl
def mipsGrowthWith (source text : ByteArray) (tag : Nat) (place : ByteArray → Except String ByteArray) : Except String ByteArray := do
  let versions ← mipsPathVersions source
  let cleaned ← mipsPathSource (← view source) source false
  let out ← place cleaned
  let visible := (StringTable.findNullFrom text 0 0).getD text
  retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
  need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
  need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
  retainRuntimeRelocations source out
  return out

private theorem storedMiss (bad : StoredRunpath.read src=.error why) :
    StoredRunpath.setWithCapacity v src text=.error why ∧ StoredRunpath.samePath src text=false := by
  have prep : StoredRunpath.prepare v src text=.error why := by
    unfold StoredRunpath.prepare
    rw [bad]; rfl
  have cap : StoredRunpath.capacityPlan src=.error why := by
    unfold StoredRunpath.capacityPlan
    split <;> rename_i h
    · cases bad.symm.trans h; rfl
    · cases bad.symm.trans h
  have cs : StoredRunpath.capacitySource src=.error why := by
    unfold StoredRunpath.capacitySource
    rw [cap]; rfl
  constructor
  · unfold StoredRunpath.setWithCapacity StoredRunpath.set
    simp only [prep,cs,bind,Except.bind]
  · unfold StoredRunpath.samePath StoredRunpath.observe
    rw [bad]; rfl

private theorem badStorage (v : View) (src text : ByteArray) (s : Source v src text)
    (why : String) (page tag : Nat) :
    (do unless appendedPath s.refs tag text do throw why
        let out ← insertDynamicString src text tag false none page false true
        retainedPathStorage v (← view out) src out
        return out) ≠ (.ok result : Except String ByteArray) := by
  intro h
  split at h
  · cases put : insertDynamicString src text tag false none page false true with
    | error e => simp [put,bind,Except.bind,pure,Except.pure] at h
    | ok b =>
      cases reopened : view b with
      | error e => simp [put,reopened,bind,Except.bind,pure,Except.pure] at h
      | ok w =>
        have no := storage_refuses (src:=src) (dst:=b) (w:=w) s.tableAt s.selected s.large
        cases refused : retainedPathStorage v w src b with
        | error e => simp [put,reopened,refused,bind,Except.bind,pure,Except.pure] at h
        | ok u => exact no refused
  · contradiction

/-- The selection equation preserves every outcome of the reached growth continuation. -/
theorem dispatch (s : Source v src text) (hv : view src=.ok v) (force : Bool)
    (miss : StoredRunpath.read src=.error why) :
    let tag := if force then 15 else 29
    setClassPath src text force none page false =
      mipsGrowthWith src text tag (fun b => insertDynamicString b text tag false none page false true (mipsPath:=true)) := by
  let tag := if force then 15 else 29
  dsimp only
  obtain ⟨missCapacity,missSame⟩ := storedMiss (v:=v) (text:=text) miss
  have nonempty : text.isEmpty=false := by
    have h := s.long
    change (text.size == 0) = false
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  unfold setClassPath
  simp only [hv,okBind,s.strings,Option.isNone_none,Bool.and_true,missCapacity,missSame,ite_false,
    s.present,ite_true,pure_bind]
  simp only [Bool.not_false,Bool.and_true,Bool.true_and,s.mips,nonempty]
  cases h : replaceSlot src text force page none true with
  | ok b => exact False.elim (slot_refuses hv s.toSlotOrigin h)
  | error e =>
    have no := fun {b} => badStorage (result:=b) v src text s e page tag
    generalize hprev : (do unless appendedPath s.refs tag text do throw e
                           let out ← insertDynamicString src text tag false none page false true
                           retainedPathStorage v (← view out) src out
                           return out) = result
    cases result with
    | ok b => exact False.elim (no hprev)
    | error err =>
      cases ha : appendedPath s.refs tag text <;>
        simp [ha,s.mips,nonempty,bind,Except.bind,pure,Except.pure] at hprev ⊢
      all_goals try rw [hprev]
      all_goals simp [mipsGrowthWith,hv,tag,bind,Except.bind,pure,Except.pure]
end Patchelf.Research.Growth.Outer
