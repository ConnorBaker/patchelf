import DependencyFileIO
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded
open DirectRemoval (options writeOutput ioLeft)
namespace DependencyPublication
inductive Op where
  | balanced (n : ByteArray)
  | replace (old name : ByteArray)
def Op.args (r : Op) (dest : String) : FlagArgs :=
  match r with
  | .balanced n => {values := [("--output",.inl dest),("--add-needed",.inr n),("--remove-needed",.inr n)],files := #["input.elf"]}
  | .replace old name => {values := [("--output",.inl dest)],replacements := [(old,name)],files := #["input.elf"]}
def Op.edit (r : Op) : DependencyEdit :=
  match r with
  | .balanced n => .request [n] [n] []
  | .replace old name => .request [] [] [(old,name)]
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1800000
theorem noCache (src out : ByteArray) (alt : Unit → Except String ByteArray)
    (a : (noRuntimeCache src.size).run src=.ok ((),ss)) (b : (noRuntimeCache out.size).run out=.ok ((),tt)) :
    cacheRemovalPublication src out alt false=.ok out := by
  unfold cacheRemovalPublication cachePublication
  dsimp only
  by_cases h : ((src[4]? == some 1 || src[5]? == some 2) && src != out)=true <;>
    simp [h,a,b,bind,Except.bind,pure,Except.pure]
private theorem publish (r : Op) (src out : ByteArray) (dest : String) (dbg : Bool) (path : System.FilePath)
    (im : linuxMips32 src=false) : publishPathFile (r.args dest) (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
  let a := r.args dest
  have roles : publishedMipsRoles a (options dest dbg) src out none=.ok () := by
    simp [publishedMipsRoles,retainMipsRoles,im,pure,Except.pure]
  have pp : publishFlagFile a (options dest dbg) path src out=writeOutput ⟨dest⟩ out := by
    unfold publishFlagFile
    cases r <;> change (if (out != src || true) = true then writeOutput ⟨dest⟩ out else pure ()) = _ <;> simp
  have inner : publishPathFile a (options dest dbg) path src out =
      (IO.ofExcept (publishedMipsRoles a (options dest dbg) src out none) >>= fun _ =>
      publishFlagFile a (options dest dbg) path src out >>= fun _ =>
      if (src != out && false) = true then warnKeptSymbol src out else pure ()) := by cases r <;> rfl
  rw [inner]
  simp only [roles,IO.ofExcept,ioLeft,pp,Bool.and_false,Bool.false_eq_true,ite_false]
  funext w
  change EST.bind (writeOutput ⟨dest⟩ out) _ w = _
  cases h : writeOutput ⟨dest⟩ out w <;> simp only [EST.bind,h] <;> rfl

theorem changed (a : FlagArgs) (e : DependencyEdit) (src : ByteArray) (q : Span)
    (seen : dependencyReadings src q=.ok old) (diff : (old == old.map e.apply)=false) :
    checkDependencyRequest src src q a e=.error "ordered dependency roles differ" := by
  simp [checkDependencyRequest,checkDependencyRoles,seen,diff,need,bind,Except.bind,pure,Except.pure]

theorem reached (r : Op) (src out : ByteArray) (q : Span) (dest : String) (dbg : Bool) (path : System.FilePath)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (im : linuxMips32 src=false)
    (cursor : dependencyCursor src=some q) (cache : (noRuntimeCache src.size).run src=.ok ((),ss))
    (final : (noRuntimeCache out.size).run out=.ok ((),tt))
    (first : checkDependencyRequest src src q (r.args dest) r.edit=.error why)
    (slots : dependencySlots src q r.edit=.ok out)
    (last : checkDependencyRequest src out q (r.args dest) r.edit=.ok ()) :
    flagFile (r.args dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next := by
  let a := r.args dest
  change flagFile a _ _ _=_
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  have noFlag (k : String) : a.has k=false := by cases r <;> rfl
  have abi : a.value "--set-os-abi"=none := by cases r <;> rfl
  have request : a.pathValue "--set-rpath"=none := by cases r <;> rfl
  have ordinary : ordinaryI386Set a src=false := by cases r <;> rfl
  have so : a.bytesValue "--set-soname"=none := by cases r <;> rfl
  have flagList : a.flags=[] := by cases r <;> rfl
  have flagsOk : a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true := by cases r <;> rfl
  have ren : a.renames.isEmpty=true := by cases r <;> rfl
  have relevant : (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome || (a.bytesValue "--remove-needed").isSome)=true := by cases r <;> rfl
  have direct : ((!(a.byteStrings "--remove-needed").isEmpty && a.replacements.isEmpty) && (a.bytesValue "--add-needed").isNone)=false := by cases r <;> rfl
  have enrolled : (!a.replacements.isEmpty || !(a.byteStrings "--add-needed").isEmpty && !(a.byteStrings "--remove-needed").isEmpty)=true := by cases r <;> rfl
  have edit : DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed") a.replacements=r.edit := by cases r <;> rfl
  simp only [EST.bind,read,elf32,noFlag,abi,request,ordinary,so,flagList,List.all_nil,flagsOk,ren,relevant,direct,enrolled,edit,cursor,
    Bool.true_or,Bool.or_true,Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,Bool.or_false,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,Option.isSome_none,ioLeft]
  change checkDependencyRequest src src q a r.edit=.error why at first
  change checkDependencyRequest src out q a r.edit=.ok () at last
  simp only [noCache src src _ cache cache,noCache src out _ cache final,slots,pure_bind,cache,final,
    first,last,bind,Except.bind,pure,Except.pure,ite_self]
  change EST.bind (publishPathFile a (options dest dbg) path src out) pure next = _
  rw [publish r src out dest dbg path im]
  change EST.bind (writeOutput ⟨dest⟩ out) _ next = _
  cases h : writeOutput ⟨dest⟩ out next <;> simp only [EST.bind,h] <;> rfl
end DependencyPublication
