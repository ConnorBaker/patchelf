import ModeFile
import ModePublishedRoles
import NoOS
import NarrowNames
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand
set_option linter.unusedSimpArgs false
private theorem io_ok (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem io_pure_bind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f)=f x := rfl
private theorem epure (x : α) : (pure x : Except String α)=.ok x := rfl

def output (dest : String) (out : ByteArray) : IO Unit := do
 let dest : System.FilePath := ⟨dest⟩
 let fresh := !(←dest.pathExists)
 IO.FS.writeBinFile dest out
 if fresh && !System.Platform.isWindows then
  let chmod ← IO.Process.output {cmd:="chmod",args:=#["+x","--",dest.toString]}
  if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def warning (src out : ByteArray) : IO Unit := do
 if src != out then
  if let some i := keptUnnamedSymbol? src out then
   IO.eprintln s!"warning: symbol table entry refers to an unnamed section (index {i}); section reference preserved"

theorem mips_published (mips : linuxMips32 src=true)
 (ready : mipsModePublication src out text (if force then 15 else 29)=.ok ()) :
 publishedMipsRoles (request text dest force) (options dest force) src out none=.ok () := by
 cases force <;>
 unfold publishedMipsRoles
 all_goals split <;> simp [request,options,FlagArgs.ordinaryPathSet,FlagArgs.pathValue,FlagArgs.value,
  FlagArgs.bytesValue,FlagArgs.has,List.lookup,mips,options] at ready ⊢
 all_goals simp [ready,epure]
 all_goals rfl

private theorem startup_source (class_ : src[4]?=some 1) (machine : src[18]?≠some 62) :
 retainStartupTable src out none=.ok out := by simp [retainStartupTable,class_,machine,epure]
private theorem evidence_source (names : pathNameSource src=.ok none) :
 PathOccurrences.evidence src text force=.ok (.registered none) := by
 simp [PathOccurrences.evidence,names,epure,bind,Except.bind]
attribute [local irreducible] retainStartupTable PathOccurrences.evidence
 osPathPayloads checkPathStringRoles pathNameSource

set_option maxHeartbeats 1500000 in
theorem file_output (src out text : ByteArray) (dest : String) (force : Bool)
 (path : System.FilePath) (class_ : src[4]?=some 1) (machine : src[18]?≠some 62)
 (os : osPathPayloads src=.ok #[]) (os' : osPathPayloads out=.ok #[])
 (names : pathNameSource src=.ok none)
 (roles : checkPathStringRoles src out (some (if force then 15 else 29,text)) []=.ok ()) :
 publishFlagFile (request text dest force) (options dest force) path src out = output dest out := by
 have startup := startup_source (out:=out) class_ machine
 have basis := evidence_source (text:=text) (force:=force) names
 cases force <;>
  simp only [publishFlagFile,request,options,FlagArgs.has,FlagArgs.bytesValue,
   FlagArgs.pathValue,FlagArgs.value,FlagArgs.byteStrings,FlagArgs.editsSearchPath,
   FlagArgs.replacements,FlagArgs.renames] at *
 all_goals simp only [List.lookup,List.contains_cons,List.contains_nil,List.filterMap_cons,
  List.filterMap_nil,List.all_cons,List.all_nil,beq_self_eq_true,
  Option.bind,Option.map,Sum.getLeft?,Sum.getRight?,Bool.or_false,Bool.false_or,
  Bool.and_true,Bool.true_and,Bool.not_false,Bool.not_true,Option.isSome,
  Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at *
 all_goals rw [startup]
 all_goals simp only [io_ok,io_pure_bind,basis,roles]
 all_goals simp [output,os,os',io_ok,io_pure_bind,epure,bind,Except.bind]
 all_goals intro _; rfl

private theorem lower_source (machine : src[18]?≠some 62) :
 lowerExecHeaders src out 4096=none := by
 have m : (src[18]? == some 62)=false := by simp [machine]
 change ((guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) >>= _) = none
 have g : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit)=none := by
  rw [m,Bool.and_false]
  rfl
 rw [g]
 rfl
attribute [local irreducible] lowerExecHeaders publishFlagFile

theorem path_output (src out text : ByteArray) (dest : String) (force : Bool)
 (path : System.FilePath) (class_ : src[4]?=some 1) (machine : src[18]?≠some 62)
 (mips : linuxMips32 src=true)
 (ready : mipsModePublication src out text (if force then 15 else 29)=.ok ())
 (os : osPathPayloads src=.ok #[]) (os' : osPathPayloads out=.ok #[])
 (names : pathNameSource src=.ok none)
 (roles : checkPathStringRoles src out (some (if force then 15 else 29,text)) []=.ok ()) :
 publishPathFile (request text dest force) (options dest force) path src out =
 (do output dest out; warning src out) := by
 have low := lower_source (out:=out) machine
 have mp := mips_published (dest:=dest) (force:=force) mips ready
 have file := file_output src out text dest force path class_ machine os os' names roles
 cases force <;>
  simp [publishPathFile,request,options,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.bytesValue,
   FlagArgs.pathValue,FlagArgs.value,FlagArgs.byteStrings,List.lookup,low,warning] at mp file ⊢
 all_goals rw [mp]
 all_goals simp only [io_ok,io_pure_bind,file]
 all_goals rfl

theorem path_or_needed (src out text : ByteArray) (dest : String) (force : Bool)
 (path : System.FilePath) (cache : cachePublication src out (fun _ => .error "")=.ok out)
 (reloc : retainRuntimeRelocations src out=.ok ()) :
 publishPathOrNeeded (request text dest force) (options dest force) path src out =
 publishPathFile (request text dest force) (options dest force) path src out := by
 unfold publishPathOrNeeded
 rw [cache]
 cases force <;> simp [request,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,
  FlagArgs.replacements,reloc,io_ok,io_pure_bind]
end ModeCommand
#print axioms ModeCommand.path_output
#print axioms ModeCommand.path_or_needed
