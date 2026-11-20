import SourceOne
import ForeignFile
import ForeignIngress

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded NeededReplacement OutputAction VersionWord.Joint

def literalOne (old new dest : String) : List String :=
  ["--replace-needed", old, new, "--output", dest, "input.elf"]

private theorem single (x y : ByteArray) : replacements x y x y = [(x,y)] := by
  have h : (x == x) = true := by cases x with | mk a => exact beq_self_eq_true a
  simp [replacements,bne,h]

private theorem parsedOne (old new dest : String) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (literalOne old new dest) {} true = (do
      let x ← operandBytes old 2 true
      let y ← operandBytes new 3 true
      return .files (args x y x y dest)) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [literalOne,args,single,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

/-- Publication observes cache absence on both byte arrays before it writes. -/
def cacheWrite (src out : ByteArray) (dest : String) : IO Unit := do
  if (src[4]? == some 1 || src[5]? == some 2) && src != out then
    for bytes in [src,out] do
      let _ ← IO.ofExcept ((noRuntimeCache bytes.size).run bytes)
  writeOutput ⟨dest⟩ out

theorem publishOne {x y src out : ByteArray} (dest : String) (dbg : Bool)
    (good : retainForeignOperands src out = .ok ()) :
    publishPathOrNeeded (args x y x y dest) (options dest dbg) "input.elf" src out = cacheWrite src out dest := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have base : publishFlagFile (args x y x y dest) (options dest dbg) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishFlagFile,writeOutput,args,options,FlagArgs.editsSearchPath,FlagArgs.pathValue,
      FlagArgs.has,FlagArgs.value,List.lookup,left]
  have path : publishPathFile (args x y x y dest) (options dest dbg) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishPathFile,base,show (args x y x y dest).pathValue "--set-rpath" = none from rfl,
      unitEnd,Id.run,show (pure out : Id ByteArray) = out from rfl]
  simp only [publishPathOrNeeded,cacheWrite,show (args x y x y dest).editsSearchPath = false from rfl,
    show (args x y x y dest).replacements.isEmpty = false from rfl,good,IO.ofExcept,left,path,
    Bool.not_false,Bool.false_eq_true,↓reduceIte]

theorem publicOne {old new dest : String} {x y src : ByteArray}
    {start w entered : Void IO.RealWorld}
    (rawOld : operandBytes old 2 true start = .ok x w)
    (rawNew : operandBytes new 3 true w = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (read : Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (ready : OneKey src x y) :
    ∃ out, foreignReplaceWithSpelling src [(x,y)] 4096 = .ok out ∧
      main (literalOne old new dest) start = commandAction (cacheWrite src out dest) entered := by
  obtain ⟨_,_,_,_,all⟩ := ready
  obtain ⟨out,run,_,_,keep⟩ := all 4096
  refine ⟨out,run,?_⟩
  have dispatch : main (literalOne old new dest) = runFlags (literalOne old new dest) true := by
    simp only [literalOne,main,literal_dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  refine parsed_action_at _ rfl dest x y x y src _ _ _ ?_ named read ?_
  · rw [parsedOne _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,rawOld]
    change EST.bind _ _ _ = _
    simp only [EST.bind,rawNew]; rfl
  · intro dbg p q hit
    exact foreign_file_then _ _ _ _ _ _ _ _ _ _ _ hit foreign (by rw [single]; exact run) (publishOne dest dbg keep)
end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.publicOne
