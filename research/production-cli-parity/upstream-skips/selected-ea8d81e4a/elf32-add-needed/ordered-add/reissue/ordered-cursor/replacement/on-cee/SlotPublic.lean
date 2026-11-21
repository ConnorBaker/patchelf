import SlotSupport
import DirectPublication
open Patchelf Elf CLI ClassView OrderedAdd I386Image StoredNeeded ClassView.NeededRoleRows
open DirectRemoval (options writeOutput ioLeft)
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1500000
namespace CursorProvider
private theorem publish (src out old name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (im : linuxMips32 src=false) :
    publishPathFile (bare old name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
  have roles : publishedMipsRoles (bare old name dest) (options dest dbg) src out none=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile (bare old name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
    unfold publishFlagFile
    change (if (out != src || true) = true then writeOutput ⟨dest⟩ out else pure ()) = _
    simp
  have inner : publishPathFile (bare old name dest) (options dest dbg) path src out =
      (IO.ofExcept (publishedMipsRoles (bare old name dest) (options dest dbg) src out none) >>= fun _ =>
      publishFlagFile (bare old name dest) (options dest dbg) path src out >>= fun _ =>
      if (src != out && false) = true then warnKeptSymbol src out else pure ()) := rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ out) _ w = _
  cases h : writeOutput ⟨dest⟩ out w <;> simp only [EST.bind,h] <;> rfl

def select (src out old name : ByteArray) (q : Span) (dest : String) : Except String ByteArray := do
  let dst ← cacheRemovalPublication src out (replacementAlternative (bare old name dest) src) false
  checkDependencyRequest src dst q (bare old name dest) (.request [] [] [(old,name)])
  return dst

theorem selects (r : EffectAt src out old name q) (dest : String)
    (changeIt : (r.before == r.before.map (DependencyEdit.request [] [] [(old,name)]).apply)=false) :
    select src src old name q dest=.error "ordered dependency roles differ" ∧
    select src out old name q dest=.ok out := by
  obtain ⟨ss,orig,final⟩ := r.cache
  have keep {b : ByteArray} (hb : (noRuntimeCache b.size).run b=.ok ((),ss)) :
      cacheRemovalPublication src b (replacementAlternative (bare old name dest) src) false=.ok b := by
    unfold cacheRemovalPublication cachePublication
    dsimp only
    by_cases h : ((src[4]? == some 1 || src[5]? == some 2) && src != b)=true <;>
      simp [h,orig,hb,bind,Except.bind,pure,Except.pure]
  constructor
  · simp [select,keep orig,checkDependencyRequest,r.source,changeIt,need,bind,Except.bind,pure,Except.pure]
  · simp [select,keep final,r.normal,bind,Except.bind,pure,Except.pure]

theorem reached (src out old name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (cursor : dependencyCursor src=some q)
    (first : select src src old name q dest=.error err)
    (words : dependencySlots src q (.request [] [] [(old,name)])=.ok out)
    (last : select src out old name q dest=.ok out) :
    flagFile (bare old name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  have abi : (bare old name dest).value "--set-os-abi"=none := rfl
  have request : (bare old name dest).pathValue "--set-rpath"=none := rfl
  have ordinary : ordinaryI386Set (bare old name dest) src=false := rfl
  have hpure : (bare old name dest).ordinaryPathSet=false := rfl
  have noFlag (k : String) : (bare old name dest).has k=false := rfl
  have so : (bare old name dest).bytesValue "--set-soname"=none := rfl
  have noR : (bare old name dest).bytesValue "--remove-needed"=none := rfl
  have empty : (bare old name dest).replacements.isEmpty=false := rfl
  simp only [EST.bind,read,elf32,Bool.true_or,noFlag,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
    abi,request,ordinary,hpure,so,Option.isSome_none,Bool.and_false,ioLeft,Bool.not_true,Bool.not_false,
    Bool.true_and,Option.isSome_some,noR,empty,Bool.false_or]
  have flagsOk : (bare old name dest).values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := rfl
  have ren : (bare old name dest).renames.isEmpty=true := rfl
  have na : (bare old name dest).bytesValue "--add-needed"=none := rfl
  have added : (bare old name dest).byteStrings "--add-needed"=[] := rfl
  have libs : (bare old name dest).byteStrings "--remove-needed"=[] := rfl
  simp only [im,flagsOk,ren,noR,na,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,
    List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,
    noFlag,ioLeft,IO.ofExcept,Option.isSome_none,Option.isSome_some,Option.isNone_none,empty,added,libs,cursor]
  have fl : (bare old name dest).flags=[] := rfl
  have rep : (bare old name dest).replacements=[(old,name)] := rfl
  simp only [fl,List.all_nil,ite_true,rep]
  unfold select at first last
  simp only [bind,Except.bind,pure,Except.pure] at first last
  simp only [words,bind,Except.bind,pure,Except.pure,first,last]
  change EST.bind (publishPathFile (bare old name dest) (options dest dbg) path src out) pure next = _
  rw [publish src out old name dest dbg path im]
  change EST.bind (writeOutput ⟨dest⟩ out) _ next = _
  cases h : writeOutput ⟨dest⟩ out next <;> simp only [EST.bind,h] <;> rfl
end CursorProvider
