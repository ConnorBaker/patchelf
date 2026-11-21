import Patchelf.Main
import Patchelf.Elf.PathRoleRequest
import Consumer
open Patchelf Elf CLI ClassView
namespace Mixed
def names (newName : ByteArray) : List StoredNeeded.Names := [("libchoice.so".toUTF8,newName)]
def args (newName : ByteArray) (force : Bool) : FlagArgs := {
  flags := if force then ["--force-rpath"] else []
  values := [("--set-rpath",.inr "$ORIGIN/a".toUTF8),("--output",.inl "dest")]
  replacements := names newName }
def written (dst : System.FilePath) (out : ByteArray) : IO Unit := do
  let newFile := !(← dst.pathExists)
  IO.FS.writeBinFile dst out
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd := "chmod",args := #["+x","--",dst.toString]}
    if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

private theorem pureIO (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
theorem published (newName : ByteArray) (opts : Options) (file : System.FilePath) (mode : opts.forceRpath = false)
    (first : src[4]? = some 1)
    (obs : PathOccurrences.evidence src "$ORIGIN/a".toUTF8 false = .ok (.registered none))
    (os : osPathPayloads src = .ok #[]) (os' : osPathPayloads dst = .ok #[])
    (action : RoleRequest src dst (some (29,"$ORIGIN/a".toUTF8)) (names newName) stringRefTag) :
    publishFlagFile (args newName false) opts file src dst none =
      written (opts.outputPath.getD file) dst := by
  have startup : retainStartupTable src dst opts.pageSize = .ok dst := by simp [retainStartupTable,first,pure,Except.pure]
  have pub := action.checked
  unfold publishFlagFile
  simp only [args,FlagArgs.has, FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,FlagArgs.byteStrings,
    FlagArgs.editsSearchPath,List.contains_nil,List.contains_cons,List.lookup_cons,List.lookup_nil,
    List.all_nil,List.all_cons,List.any_nil, Option.map_none, Option.bind_some, Option.bind_none,
    Option.getD_some,Option.isSome_none,Option.isSome_some,Option.isNone_none,Option.isNone_some,
    Sum.getRight?,Sum.elim,Option.map_some,String.reduceBEq,Bool.false_or,Bool.or_true,Bool.true_or,
    Bool.true_and,Bool.and_true,Bool.false_and,Bool.and_false,Bool.not_true,Bool.not_false,
    if_true,if_false,Bool.false_eq_true,not_false_eq_true,decide_true,beq_self_eq_true,
    mode,startup,pureIO,IO.ofExcept,obs,pub,os,os',bind_pure]
  have neq : (true != false) = true := rfl
  have option : (Sum.inl "dest" : String ⊕ ByteArray).getLeft?.isSome = true := rfl
  by_cases changed : (dst != src) = true <;> simp [changed,neq,option,pureIO,written,pure,Except.pure,bind,Except.bind] 
  try rfl
end Mixed
