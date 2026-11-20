import ForeignArgs
import ForeignCache
set_option linter.unusedSimpArgs false

namespace Patchelf.Research.NeededPublic
open Elf CLI OutputAction
open Elf.StoredNeeded

private theorem unitEnd (a : IO Unit) : (do a; pure ()) = a := by
  funext w
  change EST.bind a _ w = _
  cases h : a w with
  | error e w' => simp only [EST.bind,h]
  | ok u w' => cases u; simp only [EST.bind,h]; rfl

theorem publish_foreign (old new u z : ByteArray) (dest : String) (dbg : Bool) (src out : ByteArray)
    (cs ds : List ClassView.Span)
    (cache : (noRuntimeCache src.size).run src = .ok ((),cs))
    (fresh : (noRuntimeCache out.size).run out = .ok ((),ds))
    (keep : NeededReplacement.retainForeignOperands src out = .ok ()) :
    publishPathOrNeeded (args old new u z dest) (options dest dbg) "input.elf" src out =
      writeOutput ⟨dest⟩ out := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have base : publishFlagFile (args old new u z dest) (options dest dbg) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishFlagFile,writeOutput,args,options,FlagArgs.editsSearchPath,FlagArgs.pathValue,
      FlagArgs.has,FlagArgs.value,List.lookup,left]
  have publish : publishPathFile (args old new u z dest) (options dest dbg) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishPathFile,base,show (args old new u z dest).pathValue "--set-rpath" = none from rfl,unitEnd,Id.run,show (pure out : Id ByteArray) = out from rfl]
  by_cases c : (((src[4]? == some 1 || src[5]? == some 2) && src != out) = true)
  all_goals
    simp only [publishPathOrNeeded,c,↓reduceIte, List.forIn_cons,List.forIn_nil,cache,fresh,IO.ofExcept,
      keep,show (args old new u z dest).editsSearchPath = false from rfl,
      show (args old new u z dest).replacements.isEmpty = false from rfl,
      Bool.not_false,Bool.false_eq_true,left,publish]

theorem foreign_file_at (old new u z : ByteArray) (dest : String) (dbg : Bool) (src out : ByteArray)
    (cs ds : List ClassView.Span) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (run : NeededReplacement.foreignReplaceWithSpelling src (replacements old new u z) 4096 = .ok out)
    (cache : (noRuntimeCache src.size).run src = .ok ((),cs))
    (fresh : (noRuntimeCache out.size).run out = .ok ((),ds))
    (keep : NeededReplacement.retainForeignOperands src out = .ok ()) :
    flagFile (args old new u z dest) (options dest dbg) "input.elf" w = writeOutput ⟨dest⟩ out w' := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  let a := args old new u z dest
  have fast : ((src[4]? == some 1 || src[5]? == some 2) && a.renames.isEmpty &&
      a.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath","--print-needed","--print-rpath"].contains k) &&
      a.values.all (fun x => ["--add-needed","--remove-needed","--output","--page-size"].contains x.1) &&
      (!a.replacements.isEmpty || (a.value "--add-needed").isSome || (a.value "--remove-needed").isSome || a.has "--remove-rpath")) = true := by
    rw [foreign]; rfl
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "input.elf" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  rw [flagFile, readBind]
  dsimp only
  rw [if_pos fast]
  rw [if_neg (show ¬ ((args old new u z dest).has "--print-needed" || (args old new u z dest).has "--print-rpath") = true from (by decide : false ≠ true))]
  rw [if_neg (show ¬ ((args old new u z dest).replacements.isEmpty || ((args old new u z dest).value "--remove-needed").isSome ||
    (args old new u z dest).has "--remove-rpath") = true from (by decide : false ≠ true))]
  have replaced : replaceForeignNeeded (args old new u z dest) src = pure out := by
    simp only [replaceForeignNeeded,show (args old new u z dest).replacements = (replacements old new u z) from rfl,
      show (replacements old new u z).isEmpty = false from rfl, show (args old new u z dest).value "--page-size" = none from rfl,Option.bind_none,
      Option.getD_none,Bool.false_eq_true,↓reduceIte,run,IO.ofExcept]
  simp only [left,replaced,show (args old new u z dest).strings "--add-needed" = [] from by simp [args,FlagArgs.strings],
    show (options dest dbg).pageSize.getD 4096 = 4096 from rfl,
    show (args old new u z dest).has "--no-clobber-old-sections" = false from rfl,
    show ClassView.addDynamicNeeded out [] 4096 false = .ok out from by simp [ClassView.addDynamicNeeded,pure,Except.pure,Bind.bind,Except.bind],
    show IO.ofExcept (Except.ok out) = (pure out : IO ByteArray) from rfl,
    publish_foreign old new u z dest dbg src out cs ds cache fresh keep]
  change (writeOutput ⟨dest⟩ out >>= pure) w' = _
  rw [show (writeOutput ⟨dest⟩ out >>= pure) = writeOutput ⟨dest⟩ out from by
    funext k; change EST.bind _ _ k = _; cases h : writeOutput ⟨dest⟩ out k <;> simp only [EST.bind,h] <;> rfl]
end Patchelf.Research.NeededPublic
