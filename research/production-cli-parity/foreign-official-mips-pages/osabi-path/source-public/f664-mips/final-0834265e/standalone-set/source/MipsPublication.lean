import MipsFile
import ModePublication
import ModePublishedRoles
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand
set_option linter.unusedSimpArgs false
private theorem io_ok (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem io_pure_bind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f)=f x := rfl
private theorem epure (x : α) : (pure x : Except String α)=.ok x := rfl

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
   FlagArgs.pathValue,FlagArgs.value,FlagArgs.byteStrings,List.lookup,low,warning,ordinaryI386Imports,ordinary_mips _ mips] at mp file ⊢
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
