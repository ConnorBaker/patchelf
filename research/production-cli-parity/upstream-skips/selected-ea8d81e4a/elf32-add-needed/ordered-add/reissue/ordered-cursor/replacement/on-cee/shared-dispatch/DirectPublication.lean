import DependencyFileIO
import DirectSource
open Patchelf Elf CLI ClassView OrderedAdd I386Image
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1500000
namespace DirectRemoval
def args (name : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--remove-needed",.inr name)],files := #["input.elf"]}
theorem publish (src out name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (im : linuxMips32 src=false) :
    publishPathFile (args name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
  have roles : publishedMipsRoles (args name dest) (options dest dbg) src out
      (some (keptDynamicStrings [name] false))=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile (args name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
    unfold publishFlagFile
    change (if (out != src || true) = true then writeOutput ⟨dest⟩ out else pure ()) = _
    simp
  have inner : publishPathFile (args name dest) (options dest dbg) path src out =
      (IO.ofExcept (publishedMipsRoles (args name dest) (options dest dbg) src out (some (keptDynamicStrings [name] false))) >>= fun _ =>
      publishFlagFile (args name dest) (options dest dbg) path src out >>= fun _ =>
      if (src != out && false) = true then warnKeptSymbol src out else pure ()) := rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ out) _ w = _
  cases h : writeOutput ⟨dest⟩ out w <;> simp only [EST.bind,h] <;> rfl

theorem reached (src out name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (cursor : (dependencyCursor src).isSome=true)
    (actual : directDependencyRemoval src [name]=.ok out) :
    flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next := by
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
  have flagsOk : (args name dest).values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := rfl
  have ren : (args name dest).renames.isEmpty=true := rfl
  have na : (args name dest).bytesValue "--add-needed"=none := rfl
  have oldR : (args name dest).byteStrings "--remove-needed"=[name] := rfl
  simp only [im,flagsOk,ren,single,na,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,
    List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,
    noFlag,ioLeft,IO.ofExcept,Option.isSome_none,Option.isSome_some,Option.isNone_none,empty,oldR,cursor,actual]
  change EST.bind (publishPathFile (args name dest) (options dest dbg) path src out) pure next = _
  rw [publish src out name dest dbg path im]
  change EST.bind (writeOutput ⟨dest⟩ out) _ next = _
  cases h : writeOutput ⟨dest⟩ out next <;> simp only [EST.bind,h] <;> rfl

 def fromSource (src name : ByteArray) (context : Span) : Except String {out : ByteArray //
    (∃ old, dependencyReadings src context=.ok old ∧
      dependencyReadings out context=.ok (old.map (DependencyEdit.request [] [name] []).apply)) ∧
    ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
      flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected non-MIPS"
  let ⟨chosen⟩ ← demand (dependencyCursor src=some context) "original external dependency selector"
  let ⟨out,actual,effect⟩ ← source src name
  have cursor : (dependencyCursor src).isSome=true := by rcases effect with ⟨q,_,h,_⟩; rw [h]; rfl
  have atContext : ∃ old, dependencyReadings src context=.ok old ∧
      dependencyReadings out context=.ok (old.map (DependencyEdit.request [] [name] []).apply) := by
    rcases effect with ⟨q,old,h,a,b⟩
    have same := Option.some.inj (h.symm.trans chosen)
    exact same ▸ ⟨old,a,b⟩
  return ⟨out,atContext,fun dest dbg path io next read => reached src out name dest dbg path io next read elf32 im cursor actual⟩
end DirectRemoval
#print axioms DirectRemoval.fromSource
