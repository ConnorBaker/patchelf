import Returned
open Patchelf Elf ClassView CLI
namespace SourceWindow
attribute [local instance] byteArrayLawfulBEq

theorem delivered (raw src out : ByteArray) (d f : String) (opts : Options)
    (reg : PathOccurrences.evidence src raw opts.forceRpath = .ok (.registered (some roles)))
    (srcDiff : src ≠ out) (wide : src[4]? = some 2) (little : src[5]? = some 1)
    (cpu : src[18]? = some 183)
    (plan : InitialLoadTail.fromImage src = .ok ds)
    (placed : InitialLoadTail.placeWith true ds out = .ok out)
    (success : pathOrNeededBytes (args raw d f) opts src out = .ok result) :
    result = (out,some out) := by
  let a := args raw d f
  have cache : cacheRemovalPublication src out (fun _ => .error "") false = .ok out := by
    simp [cacheRemovalPublication,cachePublication,wide,little]; rfl
  have low : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by simp [cpu,guard]; rfl
    rw [off]; rfl
  have okbind {α β : Type} (x : α) (g : α → Except String β) : (Except.ok x >>= g) = g x := rfl
  have edited : a.editsSearchPath = true := rfl
  have no : a.replacements.isEmpty = true := rfl
  have path : a.ordinaryPathSet = true := rfl
  have val : a.pathValue "--set-rpath" = some raw := rfl
  have diff : (src != out) = true := bne_iff_ne.mpr srcDiff
  change pathOrNeededBytes a opts src out = .ok result at success
  simp only [pathOrNeededBytes,cache,okbind,edited,if_true,no,Bool.not_true,
    Bool.false_eq_true,if_false,pure_bind] at success
  apply of_bind success; clear success; intro u success
  have noI : ordinaryI386Imports a src = none := by simp [ordinaryI386Imports,ordinaryI386Set,path,wide]
  have idp {α : Type} (x : α) : (pure x : Id α) = x := rfl
  have idb {α β : Type} (x : Id α) (k : α → Id β) : x >>= k = k x := rfl
  simp only [pathBytes,noI,idp,idb,pure_bind,path,low,
    Id.run, diff,val,Option.isSome_some,Bool.and_self,if_true] at success
  apply of_bind success; clear success; intro _ success
  cases h : flagBytes a opts src out none stringRefTag with
  | error why => simp [h,bind,Except.bind] at success
  | ok b =>
    have y := flag_return raw src out d f opts _ reg srcDiff plan placed cpu h
    simpa [h,bind,Except.bind,pure,Except.pure,y] using success.symm
end SourceWindow
