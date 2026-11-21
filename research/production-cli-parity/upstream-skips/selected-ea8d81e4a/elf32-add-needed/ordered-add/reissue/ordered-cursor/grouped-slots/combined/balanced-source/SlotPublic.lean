import SlotEffect
open Patchelf Elf CLI ClassView OrderedAdd I386Image StoredNeeded
open DirectRemoval (options writeOutput ioLeft)
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1800000
namespace BalancedSource
theorem publish (src out name : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (im : linuxMips32 src=false) :
    publishPathFile (args name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
  have roles : publishedMipsRoles (args name dest) (options dest dbg) src out
      none=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile (args name dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
    unfold publishFlagFile
    change (if (out != src || true) = true then writeOutput ⟨dest⟩ out else pure ()) = _
    simp
  have inner : publishPathFile (args name dest) (options dest dbg) path src out =
      (IO.ofExcept (publishedMipsRoles (args name dest) (options dest dbg) src out none) >>= fun _ =>
      publishFlagFile (args name dest) (options dest dbg) path src out >>= fun _ =>
      if (src != out && false) = true then warnKeptSymbol src out else pure ()) := rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ out) _ w = _
  cases h : writeOutput ⟨dest⟩ out w <;> simp only [EST.bind,h] <;> rfl


private theorem noCache (src out : ByteArray) (alt : Unit → Except String ByteArray)
    (a : (noRuntimeCache src.size).run src=.ok ((),xs))
    (b : (noRuntimeCache out.size).run out=.ok ((),ys)) :
    cacheRemovalPublication src out alt false=.ok out := by
  unfold cacheRemovalPublication
  simp only [Bool.false_and,Bool.false_eq_true,ite_false]
  unfold cachePublication
  dsimp only
  by_cases h : ((src[4]? == some 1 || src[5]? == some 2) && src != out)=true <;>
    simp [h,a,b,bind,Except.bind,pure,Except.pure]

theorem reached (src n : ByteArray) (q : Span) (g : Good src n q)
    (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (cursor : dependencyCursor src=some q) :
    flagFile (args n dest) (options dest dbg) path io=writeOutput ⟨dest⟩ g.out next := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  have abi : (args n dest).value "--set-os-abi"=none := rfl
  have request : (args n dest).pathValue "--set-rpath"=none := rfl
  have ordinary : ordinaryI386Set (args n dest) src=false := rfl
  have hpure : (args n dest).ordinaryPathSet=false := rfl
  have noFlag (k : String) : (args n dest).has k=false := rfl
  have so : (args n dest).bytesValue "--set-soname"=none := rfl
  have single : (args n dest).bytesValue "--remove-needed"=some n := rfl
  have empty : (args n dest).replacements.isEmpty=true := rfl
  simp only [EST.bind,read,elf32,Bool.true_or,noFlag,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
    abi,request,ordinary,hpure,so,Option.isSome_none,Bool.and_false,ioLeft,Bool.not_true,Bool.not_false,
    Bool.true_and,Option.isSome_some,single,empty,Bool.false_or]
  have flagsOk : (args n dest).values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := rfl
  have ren : (args n dest).renames.isEmpty=true := rfl
  have na : (args n dest).bytesValue "--add-needed"=some n := rfl
  have add : (args n dest).byteStrings "--add-needed"=[n] := rfl
  have oldR : (args n dest).byteStrings "--remove-needed"=[n] := rfl
  simp only [im,flagsOk,ren,single,na,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,
    List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,
    noFlag,ioLeft,IO.ofExcept,Option.isSome_none,Option.isSome_some,Option.isNone_none,empty,oldR,add,cursor,Option.isSome_some,Option.isNone_some]
  have flagList : (args n dest).flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath","--print-needed","--print-rpath"].contains k)=true := rfl
  simp only [flagList,ite_true]
  have pairs : (args n dest).replacements=[] := rfl
  have bad : checkDependencyRequest src src q (args n dest) (action n)=.error "ordered dependency roles differ" := by
    unfold checkDependencyRequest
    rw [g.original]; simp [g.changed,need,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  have good := g.checks dest
  have words := g.selected
  unfold action at bad good words
  obtain ⟨_,i⟩ := g.inputCache
  obtain ⟨_,o⟩ := g.finalCache
  simp only [pairs,noCache src src _ i i,noCache src g.out _ i o,i,o,bad,good,words,
    pure_bind,bind,Except.bind,pure,Except.pure]
  change EST.bind (publishPathFile (args n dest) (options dest dbg) path src g.out) pure next = _
  rw [publish src g.out n dest dbg path im]
  change EST.bind (writeOutput ⟨dest⟩ g.out) _ next = _
  cases h : writeOutput ⟨dest⟩ g.out next <;> simp only [EST.bind,h] <;> rfl


def fromSource (src n : ByteArray) (context : Span) : Except String {out : ByteArray //
    (∃ before, dependencyReadings src context=.ok before ∧
      dependencyReadings out context=.ok (before.map (action n).apply) ∧ ∀ xs ∈ before, xs.count n=1) ∧
    (∀ dest, checkDependencyRequest src out context (args n dest) (action n)=.ok ()) ∧
    ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
      flagFile (args n dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected non-MIPS"
  let ⟨cursor⟩ ← demand (dependencyCursor src=some context) "original external dependency selector"
  let g ← obtainPlan src n context
  return ⟨g.out,⟨g.initial,g.original,g.result,g.unique⟩,g.checks,fun dest dbg path io next h =>
    reached src n context g dest dbg path io next h elf32 im cursor⟩
end BalancedSource
#print axioms BalancedSource.fromSource
