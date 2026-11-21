import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd I386Image
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1500000
namespace CompiledDependencies
def args (name : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--remove-needed",.inr name)],files := #["input.elf"]}
def options (dest : String) (debug : Bool) : Options :=
  {outputPath := some ⟨dest⟩,debug := debug}

def writeOutput (dest : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest bytes
  if newFile && !System.Platform.isWindows then
    let result ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
    if result.exitCode != 0 then throw <| IO.userError result.stderr

private theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k : IO β)=k x := rfl

def edit (name : ByteArray) := DependencyEdit.request [] [name] []
theorem publish (src mid selected name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (final : {b // DependencyMeaning src b (edit name)})
    (cache : cacheRemovalPublication src mid (fun _ => .error "no alternative") true = .ok selected)
    (fixed : checkedDependencyEdit src selected (edit name)=.ok final) (im : linuxMips32 src=false) :
    publishPathOrNeeded (args name dest) (options dest dbg) path src mid none
      (replacementAlternative (args name dest) src) true (some (edit name)) =
      writeOutput ⟨dest⟩ final.val := by
  have alt : replacementAlternative (args name dest) src=(fun _ => .error "no alternative") := rfl
  have roles : publishedMipsRoles (args name dest) (options dest dbg) src final.val
      (some (keptDynamicStrings [name] false))=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile (args name dest) (options dest dbg) path src final.val = writeOutput ⟨dest⟩ final.val := by
    unfold publishFlagFile
    change (if (final.val != src || true) = true then writeOutput ⟨dest⟩ final.val else pure ()) = _
    simp
  have outer : publishPathOrNeeded (args name dest) (options dest dbg) path src mid none
      (replacementAlternative (args name dest) src) true (some (edit name)) =
      publishPathFile (args name dest) (options dest dbg) path src final.val := by
    unfold publishPathOrNeeded
    simp only [alt,cache,fixed,IO.ofExcept,ioLeft,Functor.map,Except.map]
    rfl
  rw [outer]
  have inner : publishPathFile (args name dest) (options dest dbg) path src final.val =
      (IO.ofExcept (publishedMipsRoles (args name dest) (options dest dbg) src final.val (some (keptDynamicStrings [name] false))) >>= fun _ =>
      publishFlagFile (args name dest) (options dest dbg) path src final.val >>= fun _ =>
      if (src != final.val && false) = true then warnKeptSymbol src final.val else pure ()) := rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ final.val) _ w = _
  cases h : writeOutput ⟨dest⟩ final.val w <;> simp only [EST.bind,h] <;> rfl

theorem reached (src mid selected name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (final : {b // DependencyMeaning src b (edit name)}) (io next : Void IO.RealWorld)
    (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (remove : removeDynamicStringsBytes src [name] false=.ok mid)
    (cache : cacheRemovalPublication src mid (fun _ => .error "no alternative") true=.ok selected)
    (fixed : checkedDependencyEdit src selected (edit name)=.ok final) :
    flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ final.val next := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  have abi : (args name dest).value "--set-os-abi"=none := rfl
  have request : (args name dest).pathValue "--set-rpath"=none := rfl
  have ordinary : ordinaryI386Set (args name dest) src=false := rfl
  have hpure : (args name dest).ordinaryPathSet=false := rfl
  have noFlag (k : String) : (args name dest).has k=false := rfl
  have so : (args name dest).bytesValue "--set-soname"=none := rfl
  have single : (args name dest).bytesValue "--remove-needed"=some name := rfl
  have empty : (args name dest).replacements.isEmpty=true := rfl
  simp only [EST.bind,read,elf32,Bool.true_or,noFlag,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
    abi,request,ordinary,hpure,so,Option.isSome_none,Bool.and_false,ioLeft,Bool.not_true,Bool.not_false,
    Bool.true_and,Option.isSome_some,single,empty,Bool.false_or]
  have noReplace : replaceForeignNeeded (args name dest) mid = pure mid := rfl
  have oldA : (args name dest).byteStrings "--add-needed"=[] := rfl
  have oldR : (args name dest).byteStrings "--remove-needed"=[name] := rfl
  have hp : (options dest dbg).pageSize.getD 4096=4096 := rfl
  have keep : (args name dest).has "--no-clobber-old-sections"=false := rfl
  have flagsOk : (args name dest).values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := rfl
  have ren : (args name dest).renames.isEmpty=true := rfl
  have na : (args name dest).bytesValue "--add-needed"=none := rfl
  have noAdd : addForeign src mid [] 4096 false false=.ok mid := by
    have none : addDynamicNeededBytes mid [] 4096 false = .ok mid := by
      simp [addDynamicNeededBytes,nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,pure,Except.pure]
    simp [addForeign,none,bind,Except.bind,pure,Except.pure]
  simp only [im,flagsOk,ren,single,na,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,oldA,oldR,hp,keep,
    List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,
    noFlag,ioLeft,remove,noReplace,IO.ofExcept,noAdd,Option.isSome_none,Option.isSome_some,Option.isNone_none,empty]
  change EST.bind (publishPathOrNeeded (args name dest) (options dest dbg) path src mid none
    (replacementAlternative (args name dest) src) true (some (edit name))) pure next = _
  rw [publish src mid selected name dest dbg path final cache fixed im]
  change EST.bind (writeOutput ⟨dest⟩ final.val) _ next = _
  cases h : writeOutput ⟨dest⟩ final.val next <;> simp only [EST.bind,h] <;> rfl

def fromChecks (src name : ByteArray) : Except String {final // DependencyMeaning src final (edit name) ∧
    ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
      flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ final next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected non-MIPS"
  let ⟨mid,remove⟩ ← getRead (removeDynamicStringsBytes src [name] false)
  let ⟨selected,actual⟩ ← getRead (cacheRemovalPublication src mid (fun _ => .error "no alternative") true)
  let ⟨final,fixed⟩ ← getRead (checkedDependencyEdit src selected (edit name))
  return ⟨final.val,final.property,fun dest dbg path io next read =>
    reached src mid selected name dest dbg path final io next read elf32 im remove actual fixed⟩
end CompiledDependencies
#print axioms CompiledDependencies.fromChecks
