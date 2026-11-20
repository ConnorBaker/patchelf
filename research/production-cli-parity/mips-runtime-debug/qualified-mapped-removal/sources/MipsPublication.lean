import Patchelf.CLI.Flags

namespace MipsRemoval
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def libs := ["libfoo.so".toUTF8]
def args : FlagArgs := {values := [("--output",.inl "OUT"),("--remove-needed",.inr "libfoo.so".toUTF8)], files := #["INPUT"]}
def opts (dbg : Bool) : Options := {debug := dbg, outputPath := some "OUT"}
def action := some (keptDynamicStrings libs false)
def write (out : ByteArray) : IO Unit := do
  let dest : System.FilePath := "OUT"
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest out
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
    if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

theorem cache_after {src : ByteArray} {ws : Words} {ss : List Span}
    (old : (noRuntimeCache src.size).run src = .ok ((),ss)) (allow : Licensed src ws ss) :
    (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),ss) := by
  rw [emit_size]
  exact (noRuntimeCache src.size).replay old (fun _ h => emit_read allow h)

private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem endIO (a : IO Unit) : (do a; pure ()) = a := by
  funext w
  change EST.bind a _ w = _
  cases h : a w with
  | error e w' => simp only [EST.bind,h]
  | ok u w' => cases u; simp only [EST.bind,h]; rfl

theorem publish (src out : ByteArray) (ss ts : List Span) (dbg : Bool)
    (old : (noRuntimeCache src.size).run src = .ok ((),ss))
    (new : (noRuntimeCache out.size).run out = .ok ((),ts))
    (roles : retainMipsRoles src out action = .ok ()) :
    publishPathOrNeeded args (opts dbg) "INPUT" src out = write out := by
  have base : publishFlagFile args (opts dbg) "INPUT" src out = write out := by
    simp [publishFlagFile,write,opts,show args.pathValue "--set-rpath" = none from rfl,show args.has "--remove-rpath" = false from rfl,show args.editsSearchPath = false from rfl,show args.value "--output" = some "OUT" from rfl,left]
  have file : publishPathFile args (opts dbg) "INPUT" src out = write out := by
    simp only [publishPathFile,show args.pathValue "--set-rpath" = none from rfl,
      Option.isSome_none,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,Id.run,
      show (pure out : Id ByteArray) = out from rfl]
    change (do IO.ofExcept (retainMipsRoles src out action); publishFlagFile args (opts dbg) "INPUT" src out; pure ()) = _
    rw [roles,base]
    exact endIO _
  simp only [publishPathOrNeeded,show args.editsSearchPath = false from rfl,
    show args.replacements.isEmpty = true from rfl,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split
  · simp [List.forIn_cons,List.forIn_nil,old,new,IO.ofExcept,left,file]
  · exact file
theorem file_at (src out : ByteArray) (ss ts : List Span) (dbg : Bool) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "INPUT" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (mips : linuxMips32 src = true)
    (primary : removeDynamicStringsBytes src libs false = .ok src)
    (miss : (retainMipsRoles src src action).isOk = false)
    (mapped : removeMappedMips src libs false = .ok out)
    (relocs : retainRuntimeRelocations src out = .ok ())
    (old : (noRuntimeCache src.size).run src = .ok ((),ss))
    (new : (noRuntimeCache out.size).run out = .ok ((),ts))
    (roles : retainMipsRoles src out action = .ok ()) :
    flagFile args (opts dbg) "INPUT" w = write out w' := by
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "INPUT" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  rw [flagFile,readBind]
  dsimp only
  simp only [show args.has "--remove-rpath" = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    show (args.bytesValue "--set-soname").isSome = false from rfl, Bool.and_false,foreign,Bool.true_and]
  have fast : ((args.renames.isEmpty && args.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath","--print-needed","--print-rpath"].contains k) && args.values.all (fun x => ["--add-needed","--remove-needed","--output","--page-size"].contains x.1)) && (!args.replacements.isEmpty || (args.bytesValue "--add-needed").isSome || (args.bytesValue "--remove-needed").isSome || false)) = true := rfl
  simp only [fast,↓reduceIte,left]
  rw [if_neg (show ¬ (args.has "--print-needed" || args.has "--print-rpath") = true from (by decide : false ≠ true))]
  have f : args.byteStrings "--remove-needed" = libs := rfl
  simp only [f,show args.replacements.isEmpty = true from rfl,show (args.bytesValue "--add-needed").isNone = true from rfl,
    show libs.isEmpty = false from rfl, mips, Bool.not_false,Bool.true_or,Bool.and_true,↓reduceIte,
    primary,show some (keptDynamicStrings libs false) = action from rfl,miss,Bool.false_eq_true,↓reduceIte,
    mapped,relocs,Bind.bind,Except.bind,IO.ofExcept]
  change (do let v ← replaceForeignNeeded args out
             let x ← IO.ofExcept (addDynamicNeededBytes v [] 4096 false)
             let u ← publishPathOrNeeded args (opts dbg) "INPUT" src x
             pure u) w' = _
  have empty : addDynamicNeededBytes out [] 4096 false = .ok out := by simp [addDynamicNeededBytes,nameSet,pure,Except.pure]
  have repl : replaceForeignNeeded args out = pure out := rfl
  rw [repl,left,empty]
  change (do let u ← publishPathOrNeeded args (opts dbg) "INPUT" src out; pure u) w' = _
  rw [show (do let u ← publishPathOrNeeded args (opts dbg) "INPUT" src out; pure u) = publishPathOrNeeded args (opts dbg) "INPUT" src out from by
    funext k; change EST.bind _ _ _ = _; cases h : publishPathOrNeeded args (opts dbg) "INPUT" src out none k <;> simp only [EST.bind,h] <;> rfl]
  exact congrFun (publish src out ss ts dbg old new roles) w'
end MipsRemoval
