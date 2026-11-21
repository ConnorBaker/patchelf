import Primary
namespace MipsRemoval
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def libs := ["libfoo.so".toUTF8]
def args : FlagArgs := {values := [("--output",.inl "OUT"),("--remove-needed",.inr "libfoo.so".toUTF8)], files := #["INPUT"]}
def opts (dbg : Bool) : Options := {debug := dbg, outputPath := some "OUT"}
def action := some (keptDynamicStrings libs false)
private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 700000
theorem file_prefix (src out : ByteArray) (dbg : Bool) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "INPUT" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (mips : linuxMips32 src = true)
    (removed : removeMipsOrPrimary src libs false = .ok out)
    : flagFile args (opts dbg) "INPUT" w =
      publishPathOrNeeded args (opts dbg) "INPUT" src out none (replacementAlternative args src) true w'  := by
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "INPUT" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  have class_ : (src[4]? == some 1)=true := by
    have h := mips
    simp only [linuxMips32,Bool.and_eq_true] at h
    exact h.1.1
  rw [flagFile,readBind]
  dsimp only
  simp only [show args.has "--print-rpath" = false from rfl,show args.value "--set-os-abi" = none from rfl,
    show args.pathValue "--set-rpath" = none from rfl,show args.ordinaryPathSet=false from rfl,
    ordinaryI386Set,class_,show args.has "--print-interpreter" = false from rfl,Bool.false_and,Bool.false_eq_true,if_false,if_true,left]
  try simp only [show args.has "--remove-rpath" = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    show (args.bytesValue "--set-soname").isSome = false from rfl, Bool.and_false,foreign,Bool.true_and]
  have fast : ((args.renames.isEmpty && args.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath","--print-needed","--print-rpath"].contains k) && args.values.all (fun x => ["--add-needed","--remove-needed","--output","--page-size"].contains x.1)) && (!args.replacements.isEmpty || (args.bytesValue "--add-needed").isSome || (args.bytesValue "--remove-needed").isSome || false)) = true := rfl
  simp only [Bool.true_or,Bool.true_and,fast,↓reduceIte,left]
  simp only [show args.has "--print-needed"=false from rfl,Bool.false_or,Bool.false_eq_true,ite_false]
  have f : args.byteStrings "--remove-needed" = libs := rfl
  simp only [f,show args.replacements.isEmpty = true from rfl,show (args.bytesValue "--add-needed").isNone = true from rfl,
    show libs.isEmpty = false from rfl, mips, Bool.not_false,Bool.true_or,Bool.and_true,↓reduceIte,
    removed,Bind.bind,IO.ofExcept]
  change (do let v ← replaceForeignNeeded args out
             let x ← IO.ofExcept (addDynamicNeededBytes v [] 4096 false)
             let u ← publishPathOrNeeded args (opts dbg) "INPUT" src x none (replacementAlternative args src) true
             pure u) w' = _
  have empty : addDynamicNeededBytes out [] 4096 false = .ok out := by simp [addDynamicNeededBytes,nameSet,pure,Except.pure]
  have repl : replaceForeignNeeded args out = pure out := rfl
  rw [repl,left,empty]
  change (do let u ← publishPathOrNeeded args (opts dbg) "INPUT" src out none (replacementAlternative args src) true; pure u) w' = _
  rw [show (do let u ← publishPathOrNeeded args (opts dbg) "INPUT" src out none (replacementAlternative args src) true; pure u) = publishPathOrNeeded args (opts dbg) "INPUT" src out none (replacementAlternative args src) true from by
    funext k; change EST.bind _ _ _ = _; cases h : publishPathOrNeeded args (opts dbg) "INPUT" src out none (replacementAlternative args src) true k <;> simp only [EST.bind,h] <;> rfl]

end MipsRemoval
#print axioms MipsRemoval.file_prefix
