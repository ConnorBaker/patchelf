import RoleLaw
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

namespace RolePath
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray where
  rfl := by intro a; cases a with | mk x => exact beq_self_eq_true x
  eq_of_beq := by
    intro a b h
    cases a with | mk a =>
      cases b with | mk b =>
        exact congrArg ByteArray.mk (eq_of_beq (a := a) (b := b) h)

theorem notes_checked {expected : ClassView.RetainedNotes} {out : ByteArray} :
    ClassView.checkRetainedNotes expected out = .ok () ↔ ClassView.retainedNotes out = .ok expected := by
  cases h : ClassView.retainedNotes out with
  | error why => simp [ClassView.checkRetainedNotes,h,Bind.bind,Except.bind]
  | ok groups =>
    by_cases same : groups = expected
    · simp [ClassView.checkRetainedNotes,h,same,Bind.bind,Except.bind,pure,Except.pure]
    · simp [ClassView.checkRetainedNotes,h,same,Bind.bind,Except.bind]

def observes (frame : ClassView.NoteFrame) (out : ByteArray) : Prop :=
  match frame with
  | .common expected => ClassView.retainedNotes out = .ok expected
  | .byUse expected => ClassView.roleNotes out = .ok expected

theorem frame_checked {expected : ClassView.NoteFrame} {out : ByteArray} :
    expected.check out = .ok () ↔ observes expected out := by
  cases expected with
  | common v => exact notes_checked
  | byUse v => exact RoleLaw.checked

/-- This stage invokes precisely the ordinary setClassPath realization and filters its result.
    Its exact operation domain is distinct from a source-usefulness theorem for setClassPath. -/
theorem same_path (opts : Options) (cleaned path out : ByteArray) (keep : Bool) (expected : ClassView.NoteFrame) :
    cacheFreePath? opts cleaned path keep expected = some out ↔
    ClassView.setClassPath cleaned path opts.forceRpath none (opts.pageSize.getD 4096) keep = .ok out ∧
    (validateBytes out).isOk = true ∧ observes expected out := by
  cases h : ClassView.setClassPath cleaned path opts.forceRpath none (opts.pageSize.getD 4096) keep with
  | error why => simp [cacheFreePath?,h,Except.toOption]
  | ok result =>
    by_cases r : result = out
    · subst result
      cases valid : validateBytes out <;> cases hr : expected.check out with
      | error err =>
        have miss : ¬ observes expected out := fun eq => by
          have := frame_checked.mpr eq
          simp [hr] at this
        simp [cacheFreePath?,h,valid,hr,Except.toOption,Except.isOk,Except.toBool,guard,miss] <;> (intro h; cases h)
      | ok y =>
        cases y
        have seen := frame_checked.mp hr
        simp [cacheFreePath?,h,valid,hr,Except.toOption,Except.isOk,Except.toBool,guard,seen] <;> (intro h; cases h)
    · cases valid : validateBytes result <;> cases hr : expected.check result <;>
        simp [cacheFreePath?,h,valid,hr,Except.toOption,Except.isOk,Except.toBool,guard,r] <;> (intro h; cases h)

theorem legacy_uses_same (opts : Options) (input path out : ByteArray) (e : ElfFile)
    (ok : cacheFreePath? opts input path false expected = some out) :
    legacyReplaceCleanPath opts input e path (some expected) = .ok (.bytes out) := by
  simp [legacyReplaceCleanPath,ok,Bind.bind,Except.bind,pure,Except.pure]

#print axioms same_path
#print axioms legacy_uses_same
end RolePath
