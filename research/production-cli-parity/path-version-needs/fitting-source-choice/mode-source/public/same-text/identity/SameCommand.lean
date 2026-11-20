import SameSource
import FittingOccurrence
import CountedProof
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace OriginalComparison.ForceCLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] pathNameSource initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? normalize
private theorem io_left (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl
private theorem ex_left (x : α) (k : α → Except String β) : (pure x >>= k) = k x := rfl
private theorem ex_ok (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem ex_pure (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem id_pure (x : α) : (pure x : Id α) = x := rfl
private theorem id_bind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl

open Patchelf.Research.FreshPath

private theorem unit_right (x : IO Unit) : (do x; pure () : IO Unit) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

set_option linter.unusedSimpArgs false in
theorem identityPublish (text : ByteArray) (dest : String) (files : Array String)
    (path : System.FilePath) (opts : Options) (src : ByteArray) (s : PathNameSource)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) (machine : src[18]? = some 183)
    (plain : text.data.contains 0 = false)
    (elected : PathOccurrences.evidence src text opts.forceRpath = .ok (.registered (some s)))
    (has : hasRequestRole s text = true) (read : pathNameSource src = .ok (some s))
    (goal : PathOccurrences.goal src s text opts.forceRpath = .ok (normalize s.meaning)) :
    publishPathOrNeeded (args text dest files) opts path src src = output (opts.outputPath.getD path) src := by
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  have version : PathVersionNeeds.checkAfter src s src s [] {} = .ok () := by
    simp [PathVersionNeeds.checkAfter, PathVersionNeeds.check_identity, ex_ok, ex_pure]
  have reloc : retainRuntimeRelocations src src = .ok () := by simp [retainRuntimeRelocations]; rfl
  have lower : lowerExecHeaders src src (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src src opts.pageSize = .ok src := by
    simp [retainStartupTable,machine,ex_pure]
  simp [publishPathOrNeeded,cachePublication,cls,little,publishPathFile,publishFlagFile,args,keep,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,
    FlagArgs.value,List.lookup,lower,retainMipsRoles,linuxMips32,checkPathStringRoles,
    reloc,IO.ofExcept,output,Id.run,id_pure,id_bind,ex_pure,ex_ok,io_left,
    elected,has,read,goal,version,PathOccurrences.checkCounted,noNul]
  exact unit_right _
end OriginalComparison.ForceCLI
