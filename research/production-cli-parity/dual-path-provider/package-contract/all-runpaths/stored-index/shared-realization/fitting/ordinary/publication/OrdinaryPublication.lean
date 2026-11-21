import PublicationProjection
import Patchelf.CLI.Flags

open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
open Patchelf.Elf.ClassView.MappedPathSet
namespace PackageRpath.Publication

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def forceArgs (text : ByteArray) (dest : String) (files : Array String) : FlagArgs :=
  {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text)],files}

def writeOutput (dest : System.FilePath) (out : ByteArray) : IO Unit := do
  let fresh := !(← dest.pathExists)
  IO.FS.writeBinFile dest out
  if fresh && !System.Platform.isWindows then
    let p ← IO.Process.output {cmd := "chmod", args := #["+x", "--", dest.toString]}
    if p.exitCode != 0 then throw (IO.userError p.stderr)

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem okLeft (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
private theorem idPure (x : α) : (pure x : Id α) = x := rfl
private theorem idBind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl
private theorem exPure (x : α) : (pure x : Except String α) = .ok x := rfl

attribute [local irreducible] pathNameSource initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads
  PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? normalize mapStrings
  retainObjectValues retainRuntimeRelocations warnKeptSymbol ordinaryI386Imports
/-- The remaining independent content check for bare, changed, ordinary publication
    on this class and machine is OS-segment payload retention. Existing destination
    and process actions appear on both sides, including the post-write warning. -/
theorem publish (text src out : ByteArray) (s : PathNameSource) (dest : String)
    (files : Array String) (opts : Options) (path : System.FilePath)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) (machine : src[18]? = some 183)
    (plain : text.data.contains 0 = false)
    (single : PathOccurrences.multiple s = false)
    (original : pathNameSource src = .ok (some s))
    (enrolled : PathOccurrences.evidence src text opts.forceRpath = .ok (.registered (some s)))
    (changed : out ≠ src) (h : check src s text opts.forceRpath out = .ok out)
    (os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true) :
    publishPathOrNeeded (forceArgs text dest files) opts path src out =
      (do writeOutput (opts.outputPath.getD path) out; warnKeptSymbol src out) := by
  obtain ⟨t,target,_,has,meaning,reloc,version,a,b,old,fresh,objects⟩ := projections original changed h
  obtain ⟨x,y,before,after,agree⟩ := os
  have goal : PathOccurrences.goal src s text opts.forceRpath = .ok (normalize t.meaning) := by
    simp [PathOccurrences.goal,single,visible_of_plain text plain,meaning,setMeaning,exPure]
  have lower : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by
    simp [retainStartupTable,machine,exPure]
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  simp [publishPathOrNeeded,cacheRemovalPublication,cachePublication,cls,little,publishPathFile,publishFlagFile,
    ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,checkPathStringRoles,
    forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.byteStrings,FlagArgs.value,List.lookup,keep,lower,before,after,agree,reloc,version,old,fresh,objects,
    has,goal,target,enrolled,PathOccurrences.checkCounted,noNul,changed,Ne.symm changed,
    IO.ofExcept,ioLeft,okLeft,exPure,Id.run,idPure,idBind,writeOutput]

#print axioms publish
end PackageRpath.Publication
