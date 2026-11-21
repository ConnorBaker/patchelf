import Patchelf.CLI.Flags
namespace CacheRetry
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def libs := ["libbar.so".toUTF8]
def args (name : ByteArray) : FlagArgs := {values := [("--output",.inl "OUT"),("--add-needed",.inr name),("--remove-needed",.inr "libbar.so".toUTF8)], files := #["INPUT"]}
def opts : Options := {outputPath := some "OUT"}
private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 700000
theorem toPublisher (src stage out name : ByteArray) (err : String) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "INPUT" w = .ok src w')
    (class_ : (src[4]? == some 1)=true)
    (cursor : OrderedAdd.dependencyCursor src = none)
    (compacted : removeDynamicStringsBytes src libs false = .ok stage)
    (prior : addForeign src stage [name] 4096 false false = .error err)
    (chosen : cachedStoredAddition src stage libs name = .ok out) :
    flagFile (args name) opts "INPUT" w = (publishPathFile (args name) opts "INPUT" src out : IO Unit) w' := by
  have foreign : (src[4]? == some 1 || src[5]? == some 2) = true := by simp [class_]
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "INPUT" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  rw [flagFile,readBind]
  dsimp only
  simp only [foreign]
  simp only [show (args name).has "--print-rpath" = false from rfl,show (args name).value "--set-os-abi" = none from rfl,
    show (args name).pathValue "--set-rpath" = none from rfl,show (args name).ordinaryPathSet=false from rfl,
    ordinaryI386Set,class_,show (args name).has "--print-interpreter" = false from rfl,Bool.false_and,Bool.false_eq_true,if_false,if_true,left]
  try simp only [show (args name).has "--remove-rpath" = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    show ((args name).bytesValue "--set-soname").isSome = false from rfl, Bool.and_false,foreign,Bool.true_and]
  have fast : (((args name).renames.isEmpty && (args name).flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath","--print-needed","--print-rpath"].contains k) && (args name).values.all (fun x => ["--add-needed","--remove-needed","--output","--page-size"].contains x.1)) && (!(args name).replacements.isEmpty || ((args name).bytesValue "--add-needed").isSome || ((args name).bytesValue "--remove-needed").isSome || false)) = true := rfl
  simp only [Bool.true_or,Bool.true_and,fast,↓reduceIte,left]
  simp only [show (args name).has "--print-needed"=false from rfl,Bool.false_or,Bool.false_eq_true,ite_false]

  have f : (args name).byteStrings "--remove-needed" = libs := rfl
  have a : (args name).byteStrings "--add-needed" = [name] := rfl
  simp only [f,a,show (args name).replacements.isEmpty = true from rfl,
    show ((args name).bytesValue "--add-needed").isNone = false from rfl,
    show libs.isEmpty = false from rfl,cursor,Bool.not_false,Bool.not_true,Bool.and_false,
    Bool.true_or,Bool.false_or,Bool.and_true,Bool.true_and,↓reduceIte,compacted,IO.ofExcept,left]
  change (do let x ← replaceForeignNeeded (args name) stage
             let add := addForeign src x [name] 4096 false false
             if let .error _ := add then
               if let .ok result := cachedStoredAddition src x libs name then
                 return ← publishPathFile (args name) opts "INPUT" src result
             let bytes ← IO.ofExcept add
             return ← publishPathOrNeeded (args name) opts "INPUT" src bytes none (replacementAlternative (args name) src) false) w' = _
  have repl : replaceForeignNeeded (args name) stage = pure stage := rfl
  rw [repl,left,prior,chosen]
  change (publishPathFile (args name) opts "INPUT" src out >>= pure) w' = _
  change EST.bind _ _ _ = _
  cases h : (publishPathFile (args name) opts "INPUT" src out : IO Unit) w' <;> simp only [EST.bind,h] <;> rfl
end CacheRetry
