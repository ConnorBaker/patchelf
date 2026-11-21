import NoSpare
import Winner
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1500000
namespace AcceptedAdd
def args (name : ByteArray) (dest : String) (extra : Option ByteArray := none) : FlagArgs :=
  {values := [("--output",.inl dest),("--add-needed",.inr name)] ++ extra.toList.map (fun n => ("--add-needed",.inr n)), files := #["input.elf"]}
def options (dest : String) (debug : Bool) : Options :=
  {outputPath := some ⟨dest⟩,debug := debug}

def writeOutput (dest : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest bytes
  if newFile && !System.Platform.isWindows then
    let result ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
    if result.exitCode != 0 then throw <| IO.userError result.stderr

private theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k : IO β)=k x := rfl

theorem publish (src out name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (old : Uncached src) (new : Uncached out) (im : linuxMips32 src=false) (extra : Option ByteArray := none) :
    publishPathOrNeeded (args name dest extra) (options dest dbg) path src out none alt false =
      writeOutput ⟨dest⟩ out := by
  obtain ⟨_,a⟩ := old
  obtain ⟨_,b⟩ := new
  have cache : cacheRemovalPublication src out alt false=.ok out := by
    change cachePublication src out alt = .ok out
    unfold cachePublication
    simp only [a,b,bind,Except.bind,pure,Except.pure,ite_self]
  have roles : publishedMipsRoles (args name dest extra) (options dest dbg) src out none=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile (args name dest extra) (options dest dbg) path src out = writeOutput ⟨dest⟩ out := by
    unfold publishFlagFile
    cases extra <;> change (if (out != src || true) = true then writeOutput ⟨dest⟩ out else pure ()) = _
    all_goals simp
  have outer : publishPathOrNeeded (args name dest extra) (options dest dbg) path src out none alt false =
      publishPathFile (args name dest extra) (options dest dbg) path src out := by
    unfold publishPathOrNeeded
    simp only [cache,IO.ofExcept,ioLeft]
    cases extra <;> rfl
  rw [outer]
  have inner : publishPathFile (args name dest extra) (options dest dbg) path src out =
      (IO.ofExcept (publishedMipsRoles (args name dest extra) (options dest dbg) src out none) >>= fun _ =>
      publishFlagFile (args name dest extra) (options dest dbg) path src out >>= fun _ =>
      if (src != out && false) = true then warnKeptSymbol src out else pure ()) := by
    cases extra <;> rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ out) _ w = _
  cases h : writeOutput ⟨dest⟩ out w <;> simp only [EST.bind,h] <;> rfl
theorem add_one (src name : ByteArray) (names : List ByteArray) (page : Nat) (keep : Bool)
    (normalized : nameSet names=[name]) (prior : addDynamicNeededBytes src [name] page keep=.error why)
    (chosen : addBeforeDynamic src name page (policy src)=.ok out) : addForeign src src names page keep true=.ok out := by
  have one : nameSet [name]=[name] := by simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  have meaning : addedDynamicStrings names=addedDynamicStrings [name] := by
    funext refs; simp only [addedDynamicStrings,normalized,one]
  have equal : addDynamicNeededBytes src names page keep=addDynamicNeededBytes src [name] page keep := by
    simp only [addDynamicNeededBytes,meaning,one,normalized]
  simp only [addForeign,equal,prior,normalized,ite_true,bind,Except.bind,policy,chosen,Except.mapError]

theorem reached_add (src out name : ByteArray) (extra : Option ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (pick : addForeign src src (name::extra.toList) 4096 false true=.ok out) (old : Uncached src) (new : Uncached out) :
    flagFile (args name dest extra) (options dest dbg) path io=writeOutput ⟨dest⟩ out next := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  have abi : (args name dest extra).value "--set-os-abi"=none := by cases extra <;> rfl
  have request : (args name dest extra).pathValue "--set-rpath"=none := by cases extra <;> rfl
  have ordinary : ordinaryI386Set (args name dest extra) src=false := by cases extra <;> rfl
  have hpure : (args name dest extra).ordinaryPathSet=false := by cases extra <;> rfl
  have noFlag (k : String) : (args name dest extra).has k=false := rfl
  have so : (args name dest extra).bytesValue "--set-soname"=none := by cases extra <;> rfl
  have singleton : (args name dest extra).bytesValue "--add-needed"=some name := by cases extra <;> rfl
  have empty : (args name dest extra).replacements.isEmpty=true := rfl
  simp only [EST.bind,read,elf32,Bool.true_or,noFlag,Bool.false_and, Bool.false_eq_true,ite_false,ite_true,
    abi,request,ordinary,hpure,so,Option.isSome_none,Bool.and_false,ioLeft,Bool.not_true,Bool.not_false,
    Bool.true_and,Option.isSome_some,singleton,empty,Bool.false_or]
  have noRemove : removeDynamicStringsBytes src [] false=.ok src := rfl
  have noReplace : replaceForeignNeeded (args name dest extra) src = pure src := by cases extra <;> rfl
  have oldA : (args name dest extra).byteStrings "--add-needed"=name::extra.toList := by cases extra <;> rfl
  have oldR : (args name dest extra).byteStrings "--remove-needed"=[] := by cases extra <;> rfl
  have hp : (options dest dbg).pageSize.getD 4096=4096 := rfl
  have keep : (args name dest extra).has "--no-clobber-old-sections"=false := rfl
  have flagsOk : (args name dest extra).values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := by cases extra <;> rfl
  have ren : (args name dest extra).renames.isEmpty=true := rfl
  have rm : (args name dest extra).bytesValue "--remove-needed"=none := by cases extra <;> rfl
  simp only [im,flagsOk,ren,rm,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,oldA,oldR,hp,keep,
    List.isEmpty_nil,Bool.not_true,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,
    noFlag,ioLeft,noRemove,noReplace,IO.ofExcept,pick]
  change EST.bind (publishPathOrNeeded (args name dest extra) (options dest dbg) path src out none
    (replacementAlternative (args name dest extra) src)) pure next = _
  rw [publish src out name dest dbg path old new im extra]
  change EST.bind (writeOutput ⟨dest⟩ out) _ next = _
  cases h : writeOutput ⟨dest⟩ out next <;> simp only [EST.bind,h] <;> rfl
theorem reached (src out name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (prior : addDynamicNeededBytes src [name] 4096 false=.error why)
    (chosen : addBeforeDynamic src name 4096 (policy src)=.ok out) (old : Uncached src) (new : Uncached out) :
    flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next :=
  reached_add src out name none dest dbg path io next read elf32 im
    (add_one src name [name] _ _ (by simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]) prior chosen) old new
end AcceptedAdd
