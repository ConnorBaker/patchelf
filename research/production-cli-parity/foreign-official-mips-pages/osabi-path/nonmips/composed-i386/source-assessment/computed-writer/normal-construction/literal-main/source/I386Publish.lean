import GroupOrder
open Patchelf Elf ClassView StoredNeeded CLI
namespace I386Process
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
local instance : ReflBEq ByteSlice where
  rfl := by intro x; change x.beq x = true; simp [ByteSlice.beq]
open ClassLiteral GroupDispatch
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

private theorem startup_source (class_ : src[4]?=some 1) :
 retainStartupTable src out none=.ok out := by simp [retainStartupTable,class_,epure]
private theorem evidence_source (names : pathNameSource src=.ok none) :
 PathOccurrences.evidence src text force=.ok (.registered none) := by
 simp [PathOccurrences.evidence,names,epure,bind,Except.bind]
attribute [local irreducible] retainStartupTable PathOccurrences.evidence
 osPathPayloads checkPathStringRoles pathNameSource

set_option maxHeartbeats 1500000 in
theorem publish (src out text : ByteArray) (dest : String) (force : Bool)
 (enrolled : Nat → Bool) (files : Array String) (debug : Bool) (path : System.FilePath) (class_ : src[4]?=some 1)
 (os : osPathPayloads src=.ok payloads) (os' : osPathPayloads out=.ok newPayloads) (visible : (payloads==newPayloads)=true)
 (names : pathNameSource src=.ok none)
 (roles : checkPathStringRoles src out (some (if force then 15 else 29,text)) [] enrolled=.ok ()) :
 publishFlagFile (pathArgs text dest force files) (opts dest force debug) path src out (enrolled := enrolled) = output dest out := by
 have startup := startup_source (out:=out) class_
 have basis := evidence_source (text:=text) (force:=force) names
 cases force <;>
  simp only [publishFlagFile,pathArgs,opts,options,FlagArgs.has,FlagArgs.bytesValue,
   FlagArgs.pathValue,FlagArgs.value,FlagArgs.byteStrings,FlagArgs.editsSearchPath,
   FlagArgs.replacements,FlagArgs.renames] at *
 all_goals simp only [List.lookup,List.contains_cons,List.contains_nil,List.filterMap_cons,
  List.filterMap_nil,List.all_cons,List.all_nil,beq_self_eq_true,
  Option.bind,Option.map,Sum.getLeft?,Sum.getRight?,Bool.or_false,Bool.false_or,
  Bool.and_true,Bool.true_and,Bool.not_false,Bool.not_true,Option.isSome,
  Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at *
 all_goals rw [startup]
 all_goals simp only [io_ok,io_pure_bind,basis,roles]
 all_goals simp [output,os,os',visible,io_ok,io_pure_bind,epure,bind,Except.bind]
 all_goals intro _; rfl

end I386Process
