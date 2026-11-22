import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace Declared
theorem accepted (ok : preparedPath required result=.ok p) :
    result=.ok p ∧ (required=true → validateBytes p.1=.ok ()) := by
  unfold preparedPath at ok
  cases read : acceptPathPair required result with
  | error e => rw [read] at ok; contradiction
  | ok y =>
    rw [read] at ok
    cases Except.ok.inj ok
    exact y.property

theorem earlierError (required : Bool) (e : String) :
    preparedPath required (.error e)=.error e := rfl

theorem relaxed (x : Except String (ByteArray × Option ByteArray)) : preparedPath false x=x := by
  cases x <;> rfl

theorem onValid (required : Bool) (p : ByteArray × Option ByteArray) (h : validateBytes p.1=.ok ()) :
    preparedPath required (.ok p)=.ok p := by
  cases required
  · rfl
  · simp [preparedPath,acceptPathPair,Except.map]
    split <;> (split at * <;> simp_all [pure,Except.pure])
    next _ _ _ h => cases h; rfl

theorem refused (p : ByteArray × Option ByteArray) (h : validateBytes p.1=.error e) :
    preparedPath true (.ok p)=.error ("validate: "++e.message) := by
  simp [preparedPath,acceptPathPair,Except.map]
  split <;> (split at * <;> simp_all)
  next _ _ _ n => exact (Except.error.inj n).symm
end Declared
