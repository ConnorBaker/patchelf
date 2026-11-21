import I386Publish
import I386Class
open Patchelf Elf ClassView StoredNeeded CLI GroupDispatch ClassLiteral
namespace OrdinaryI386
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem lower_none (v : View) (src out : ByteArray) (page : Nat)
    (seen : view src=.ok v) (profile : v.linuxI386 src=true) : lowerExecHeaders src out page=none := by
  have narrow : v.format.wide=false := by
    simpa only [View.linuxI386,Bool.and_eq_true,Bool.not_eq_true'] using
      (show (!v.format.wide)=true from (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp profile).1).1).1)
  change ((guard ((src[16]? == some 2 && src[18]? == some 62)=true) : Option Unit) >>= _) = none
  by_cases first : (src[16]? == some 2 && src[18]? == some 62)=true
  · have go : (guard ((src[16]? == some 2 && src[18]? == some 62)=true) : Option Unit)=some () := by simp [guard,first]
    rw [go]
    change ((view src).toOption >>= _) = none
    rw [seen]
    change ((view out).toOption >>= _) = none
    cases fresh : view out with
    | error => rfl
    | ok w =>
      have no : (w.format == ⟨true,false⟩ && v.format == w.format)=false := by
        obtain ⟨wide,be⟩ := w.format
        generalize hv : v.format = ov at narrow ⊢
        obtain ⟨old,msb⟩ := ov
        cases wide <;> cases be <;> cases old <;> cases msb <;> first | rfl | contradiction
      change ((guard ((_ && _ && _ && _ && _ && _)=true) : Option Unit) >>= _) = none
      rw [no]
      rfl
  · have stop : (guard ((src[16]? == some 2 && src[18]? == some 62)=true) : Option Unit)=none := by simp [guard,first]; rfl
    rw [stop]
    rfl

def output (dest : String) (src out : ByteArray) : IO Unit := do
  I386Process.output dest out
  if src != out then warnKeptSymbol src out

private theorem okIO (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem idBind (x : α) (f : α → Id β) : ((pure x : Id α) >>= f) = f x := rfl
private theorem idPure (x : α) : (pure x : Id α) = x := rfl
private theorem pureIO (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

theorem finish (src out raw : ByteArray) (v : View) (dest file : String) (force dbg : Bool)
    (original : {r // r=ordinaryI386Imports (pathArgs raw dest force #[file]) src})
    (old : original.val=some vals) (checked : checkI386Imports vals out=.ok ())
    (seen : view src=.ok v) (profile : v.linuxI386 src=true) (mips : linuxMips32 src=false)
    (pub : publishFlagFile (pathArgs raw dest force #[file]) (opts dest force dbg)
      ⟨file⟩ src out (enrolled:=pathStringTag)=I386Process.output dest out) :
    publishPathFile (pathArgs raw dest force #[file]) (opts dest force dbg) ⟨file⟩ src out none original =
      output dest src out := by
  let a := pathArgs raw dest force #[file]
  have yes : a.ordinaryPathSet=true := by cases force <;> rfl
  have val : a.pathValue "--set-rpath"=some raw := by cases force <;> rfl
  have mipsOK (action) : publishedMipsRoles a (opts dest force dbg) src out action=pure () := by
    simp [publishedMipsRoles,retainMipsRoles,mips,pure,Except.pure]
  change publishPathFile a _ _ _ _ _ _ = _
  unfold publishPathFile
  simp only [yes,if_true,lower_none v src out _ seen profile,Id.run,idBind,idPure,mipsOK,okIO,pureIO,old,checked,val,Option.isSome_some,Bool.and_true]
  change (do IO.ofExcept (publishedMipsRoles a (opts dest force dbg) src out _)
             IO.ofExcept (checkI386Imports vals out)
             publishFlagFile (pathArgs raw dest force #[file]) (opts dest force dbg) ⟨file⟩ src out (enrolled:=pathStringTag)
             if src != out then warnKeptSymbol src out) = _
  rw [mipsOK,checked,pub]
  rfl
end OrdinaryI386
