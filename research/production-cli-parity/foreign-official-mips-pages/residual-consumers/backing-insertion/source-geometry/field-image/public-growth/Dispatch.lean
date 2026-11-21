import Early
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth.Outer
set_option linter.unusedSimpArgs false
private theorem okBind (a : α) (f : α → Except String β) : (Except.ok a >>= f)=f a := rfl
private theorem badStorage (v : View) (src text : ByteArray) (s : Source v src text)
    (why : String) (page : Nat) :
    (do unless appendedPath s.refs 15 text do throw why
        let out ← insertDynamicString src text 15 false none page false true
        retainedPathStorage v (← view out) src out
        return out) ≠ (.ok result : Except String ByteArray) := by
  intro h
  split at h
  · cases put : insertDynamicString src text 15 false none page false true with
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
theorem dispatch (s : Source v src text) (hv : view src=.ok v) :
    setClassPath src text true none page false =
      mipsGrowthWith src text 15 (fun b => insertDynamicString b text 15 false none page false true (mipsPath:=true)) := by
  have nonempty : text.isEmpty=false := by
    have h := s.long
    change (text.size == 0) = false
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  unfold setClassPath
  simp only [hv,okBind,s.strings,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
    s.present,ite_true,Option.isNone_none,Bool.not_false,Bool.and_true,pure_bind]
  cases h : replaceSlot src text true page none true with
  | ok b => exact False.elim (slot_refuses hv s.toSlotOrigin h)
  | error e =>
    have no := fun {b} => badStorage (result:=b) v src text s e page
    generalize hprev : (do unless appendedPath s.refs 15 text do throw e
                           let out ← insertDynamicString src text 15 false none page false true
                           retainedPathStorage v (← view out) src out
                           return out) = result
    cases result with
    | ok b => exact False.elim (no hprev)
    | error err =>
      cases ha : appendedPath s.refs 15 text <;>
        simp [ha,s.mips,nonempty,bind,Except.bind,pure,Except.pure] at hprev ⊢
      all_goals try rw [hprev]
      all_goals cases mipsGrowthWith src text 15 (fun b => insertDynamicString b text 15 false none page false true (mipsPath:=true)) <;> rfl
end Patchelf.Research.Growth.Outer
