import Rebind
import ForeignOutput
namespace Patchelf.Research.InterpPublication
open Patchelf.Elf Patchelf.CLI Elf.ClassView Elf.ClassView.InterpUseful OutputAction
def args (raw : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-interpreter",.inr raw)], files := #["input.elf"]}
def opts (dest : String) (debug : Bool) : Options := {debug,outputPath := some ⟨dest⟩}

private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem bself (x : ByteArray) : (x == x) = true := by cases x with | mk a => exact beq_self_eq_true a

theorem publish (raw src out : ByteArray) (dest : String) (dbg : Bool)
    (nonempty : raw.isEmpty = false) (root : view out = .ok v)
    (read : v.kernelInterpreter out = .ok (InterpSection.visible raw)) :
    publishFlagFile (args raw dest) (opts dest dbg) "input.elf" src out = writeOutput ⟨dest⟩ out := by
  simp [publishFlagFile, args, opts, FlagArgs.editsSearchPath, FlagArgs.pathValue, FlagArgs.has, FlagArgs.value,
    FlagArgs.bytesValue, List.lookup, nonempty, root, read, IO.ofExcept, left, bself, writeOutput]

set_option linter.unusedSimpArgs false in
theorem file_at (raw src : ByteArray) (dest : String) (dbg : Bool)
    (w w' : Void IO.RealWorld) (sourceRead : IO.FS.readBinFile "input.elf" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (q : ExactInput src raw) :
    ∃ out, flagFile (args raw dest) (opts dest dbg) "input.elf" w = writeOutput ⟨dest⟩ out w' ∧
      (view out >>= (·.kernelInterpreter out)) = .ok (InterpSection.visible raw) ∧
      (view out >>= (·.interpreter out)) = .ok (InterpSection.visible raw) := by
  obtain ⟨out, chosen, viewed, kern, sectionRead⟩ := exact_useful q.exactSource
  have rawRead : q.v.kernelInterpreter out = .ok (InterpSection.visible raw) := by
    simpa [viewed,Bind.bind,Except.bind] using kern
  have notEmpty : raw.isEmpty = false := by
    have g := q.exactSource.active
    cases z : raw.isEmpty <;> simp_all
  have pub := publish raw src out dest dbg notEmpty viewed rawRead
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "input.elf" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,sourceRead]
  refine ⟨out,?_,kern,sectionRead⟩
  rw [flagFile,readBind]
  have root := q.source.viewed
  let a := args raw dest
  have noRemove : (a.has "--remove-rpath" && a.replacements.isEmpty && a.renames.isEmpty &&
      a.flags.all (fun k => ["--remove-rpath","--debug","--no-sort","--no-clobber-old-sections"].contains k) &&
      a.values.all (fun (k,_) => k == "--output")) = false := rfl
  rw [if_neg (Bool.eq_false_iff.mp noRemove)]
  have noSoname : (((src[4]? == some 1 || src[5]? == some 2) && (a.bytesValue "--set-soname").isSome &&
      a.renames.isEmpty && a.flags.all (fun key => ["--debug","--no-sort","--no-clobber-old-sections",
        "--force-rpath","--print-soname","--print-rpath","--print-needed","--remove-rpath"].contains key) &&
      a.values.all (fun (key,_) => ["--set-soname","--set-rpath","--set-interpreter","--add-needed","--remove-needed",
        "--output","--page-size"].contains key)) = false) := by rw [foreign]; rfl
  rw [if_neg (Bool.eq_false_iff.mp noSoname)]
  have noNeeded : (((src[4]? == some 1 || src[5]? == some 2) && a.renames.isEmpty &&
      a.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath",
        "--print-needed","--print-rpath"].contains k) &&
      a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k) &&
      (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome || (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath")) = false) := by
    rw [foreign]; rfl
  rw [if_neg (Bool.eq_false_iff.mp noNeeded)]
  rw [show (args raw dest).bytesValue "--set-interpreter" = some raw from rfl]
  rw [root]
  change (IO.ofExcept (q.v.rebindInterpreter? src raw) >>= _) w' = _
  rw [chosen]
  simp only [IO.ofExcept,left,foreign,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false,pub]
  change EST.bind (writeOutput ⟨dest⟩ out) _ w' = _
  unfold EST.bind
  cases e : writeOutput ⟨dest⟩ out w' <;> rfl
#print axioms file_at
end Patchelf.Research.InterpPublication
