import ToPublisher
namespace CacheRetry
open Patchelf CLI Elf ClassView StoredNeeded
private theorem left {α β : Type} (x : α) (k : α→IO β) : (pure x >>= k : IO β)=k x := rfl
private theorem endIO (a : IO Unit) : (do a; pure ())=a := by
 funext w
 change EST.bind a _ w=_
 cases h : a w with
 | error e w' => simp only [EST.bind,h]
 | ok u w' => cases u; simp only [EST.bind,h]; rfl
/-- The literal ordinary write: pathExists/writeBinFile/chmod preserve their
    actual errors and world transitions. No atomicity or persistence is stated. -/
def write (out : ByteArray) : IO Unit := do
 let dest : System.FilePath := "OUT"
 let fresh := !(←dest.pathExists)
 IO.FS.writeBinFile dest out
 if fresh && !System.Platform.isWindows then
  let chmod ←IO.Process.output {cmd:="chmod",args:=#["+x","--",dest.toString]}
  if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
theorem final_write (src out name : ByteArray) (nonMips : linuxMips32 src=false) :
 publishPathFile (args name) opts "INPUT" src out=write out := by
 have base : publishFlagFile (args name) opts "INPUT" src out=write out := by
  simp [publishFlagFile,write,opts,show (args name).bytesValue "--set-interpreter"=none from rfl,
   show (args name).pathValue "--set-rpath"=none from rfl,show (args name).has "--remove-rpath"=false from rfl,
   show (args name).editsSearchPath=false from rfl,show (args name).value "--output"=some "OUT" from rfl,left]
 have removals : (((args name).has "--remove-rpath" || ((args name).bytesValue "--remove-needed").isSome) &&
  !(args name).has "--shrink-rpath" && (args name).replacements.isEmpty && (args name).renames.isEmpty &&
  ["--set-rpath","--add-rpath","--set-soname","--add-needed"].all (fun k => ((args name).bytesValue k).isNone))=false := rfl
 simp only [publishPathFile,show (args name).ordinaryPathSet=false from rfl,Bool.false_eq_true,ite_false,
 show (pure out : Id ByteArray).run=out from rfl,removals,ite_false,
 show ordinaryI386Imports (args name) src=none from rfl,
 show (args name).pathValue "--set-rpath"=none from rfl,Option.isSome_none,Bool.and_false,left]
 change (do IO.ofExcept (publishedMipsRoles (args name) opts src out none)
            publishFlagFile (args name) opts "INPUT" src out
            pure ()) = _
 have roles : publishedMipsRoles (args name) opts src out none = .ok () := by
  simp [publishedMipsRoles,retainMipsRoles,nonMips,pure,Except.pure]
 rw [roles,base]
 exact endIO _
end CacheRetry
#print axioms CacheRetry.final_write
