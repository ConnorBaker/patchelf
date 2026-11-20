import FittingRequest
import CountedProof
open Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
namespace Patchelf.Research.FittingCommand
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] pathNameSource initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? normalize

def output (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← path.pathExists)
  IO.FS.writeBinFile path bytes
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd := "chmod",args := #["+x","--",path.toString]}
    if chmod.exitCode != 0 then throw (IO.userError chmod.stderr)

def warning (src out : ByteArray) : IO Unit := do
  if let some i := keptUnnamedSymbol? src out then
    IO.eprintln s!"warning: symbol table entry refers to an unnamed section (index {i}); section reference preserved"

private theorem io_left (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl
private theorem ex_left (x : α) (k : α → Except String β) : (pure x >>= k) = k x := rfl
private theorem ex_ok (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem ex_pure (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem id_pure (x : α) : (pure x : Id α) = x := rfl
private theorem id_bind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl

theorem publish (text : ByteArray) (dest : String) (files : Array String) (path : System.FilePath)
    (opts : Options) (src out : ByteArray) (s t : PathNameSource)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) (machine : src[18]? = some 183)
    (different : src ≠ out) (plain : text.data.contains 0 = false)
    (elected : PathOccurrences.evidence src text opts.forceRpath = .ok (.registered (some s)))
    (has : hasRequestRole s text = true) (read : pathNameSource out = .ok (some t))
    (goal : PathOccurrences.goal src s text opts.forceRpath = .ok (normalize t.meaning))
    (version : PathVersionNeeds.checkAfter src s out t [] {} = .ok ())
    (objects : ∃ pre post, initialObjectsAt src s = .ok pre ∧ initialObjectsAt out t = .ok post ∧ (pre == post) = true)
    (os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true)
    (reloc : retainRuntimeRelocations src out = .ok ()) :
    publishPathOrNeeded (args text dest files) opts path src out =
      (do output (opts.outputPath.getD path) out; warning src out) := by
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  have lower : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by
    simp [retainStartupTable,machine,ex_pure]
  obtain ⟨oa,ob,ra,rb,same⟩ := os
  obtain ⟨pre,post,pa,pb,kept⟩ := objects
  simp [publishPathOrNeeded,cachePublication,cls,little,publishPathFile,publishFlagFile,args,keep,ra,rb,same,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,
    FlagArgs.value,List.lookup,lower,retainMipsRoles,linuxMips32,checkPathStringRoles,
    reloc,IO.ofExcept,output,warning,Id.run,id_pure,id_bind,ex_pure,ex_ok,io_left,
    different,elected,has,read,goal,pa,pb,kept,version,PathOccurrences.checkCounted,noNul,need]
  rfl
end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.publish
