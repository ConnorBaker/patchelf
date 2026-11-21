import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
namespace ModeOnly
theorem previouslyAccepted (a : FlagArgs) (opts : Options) (src dst : ByteArray) (action)
    (old : ClassView.retainMipsRoles src dst action=.ok ()) :
    publishedMipsRoles a opts src dst action=.ok () := by simp [publishedMipsRoles,old]; rfl
theorem sameContinuation (a : FlagArgs) (opts : Options) (src dst : ByteArray) (action)
    (old : ClassView.retainMipsRoles src dst action=.ok ()) (next : Unit → IO α) :
    (IO.ofExcept (publishedMipsRoles a opts src dst action) >>= next) =
      (IO.ofExcept (ClassView.retainMipsRoles src dst action) >>= next) := by
  rw [previouslyAccepted a opts src dst action old,old]
theorem extensionAccepted (a : FlagArgs) (opts : Options) (src dst text : ByteArray) (action) (why)
    (old : ClassView.retainMipsRoles src dst action=.error why)
    (ordinary : a.ordinaryPathSet=true) (isMips : ClassView.linuxMips32 src=true)
    (request : a.pathValue "--set-rpath"=some text)
    (mode : mipsModePublication src dst text (if opts.forceRpath then 15 else 29)=.ok ()) :
    publishedMipsRoles a opts src dst action=.ok () := by
  simp [publishedMipsRoles,old,ordinary,isMips,request,mode]; rfl
end ModeOnly
#print axioms ModeOnly.previouslyAccepted
#print axioms ModeOnly.extensionAccepted
namespace ModeOnly
open ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Rows := Array (Nat × ByteArray)
abbrev paths (xs : Rows) := xs.filter (fun r => pathTag r.1)
abbrev one (text : ByteArray) (xs : Rows) := (paths xs).map Prod.snd == #[text]
abbrev retag (tag : Nat) (xs : Rows) := xs.map fun (k,n) => if pathTag k then (tag,n) else (k,n)

theorem publicationOfReads (src dst text : ByteArray) (tag : Nat) (v w : View) (xs ys : Rows)
    (old fresh : List (Nat × List (Option (Nat × Nat) × Rows)))
    (s : view src = .ok v) (t : view dst = .ok w)
    (l : v.dynamicStrings src = .ok xs) (r : w.dynamicStrings dst = .ok ys)
    (p : v.mipsRoles src false = .ok old) (q : w.mipsRoles dst false = .ok fresh)
    (profile : (one text xs && old.all (fun (_,rs) => rs.all (fun (_,rows) => one text rows))) = true)
    (linked : ys = retag tag xs) (mapped : fresh = old.map (fun (page,rs) =>
      (page,rs.map (fun (debug,rows) => (debug,retag tag rows))))) :
    mipsModePublication src dst text tag = .ok () := by
  simp only [mipsModePublication,s,t,l,r,p,q,bind,Except.bind]
  simp only [one,paths,retag] at profile linked mapped
  simp [profile,linked,mapped,need,pure,Except.pure]
end ModeOnly
#print axioms ModeOnly.publicationOfReads

namespace ModeOnly
open ClassView
private def previous (input out text : ByteArray) (tag : Nat) : Except String Unit := do
  let v ← ClassView.view input
  let w ← ClassView.view out
  let before ← v.dynamicStrings input
  let after ← w.dynamicStrings out
  let paths := fun (rows : Array (Nat × ByteArray)) => rows.filter (fun r => ClassView.pathTag r.1)
  let one := fun rows => (paths rows).map Prod.snd == #[text]
  let retag := fun (rows : Array (Nat × ByteArray)) => rows.map fun (k,n) => if ClassView.pathTag k then (tag,n) else (k,n)
  let old ← v.mipsRoles input false
  let fresh ← w.mipsRoles out false
  ClassView.need (one before && old.all (fun (_,rs) => rs.all (fun (_,rows) => one rows)) &&
    old.any (fun (_,rs) => rs.any (fun (_,rows) => paths rows != paths before))) "expected differing MIPS path modes"
  ClassView.need (after == retag before && fresh == old.map (fun (page,rs) =>
    (page,rs.map (fun (debug,rows) => (debug,retag rows))))) "published MIPS path mode differs"


private theorem weakerBind {m : Except String α} {f g : α → Except String Unit}
    (next : ∀ x, f x = .ok () → g x = .ok ()) :
    (m >>= f) = .ok () → (m >>= g) = .ok () := by
  cases m with
  | error _ => simp [bind,Except.bind]
  | ok x => exact next x

private theorem weakenNeed (a b : Bool) (why newWhy : String) (next : Except String Unit) :
    (need (a && b) why >>= fun _ => next) = .ok () →
      (need a newWhy >>= fun _ => next) = .ok () := by
  cases a <;> cases b <;> simp [need,bind,Except.bind,pure,Except.pure,throw]

theorem acceptsPrevious (src dst text : ByteArray) (tag : Nat) :
    previous src dst text tag = .ok () → mipsModePublication src dst text tag = .ok () := by
  unfold previous mipsModePublication
  iterate 6 (apply weakerBind; intro x)
  exact weakenNeed _ _ _ _ _
end ModeOnly
#print axioms ModeOnly.acceptsPrevious

namespace ModeOnly
private def previousCaller (a : FlagArgs) (opts : Options) (input out : ByteArray)
    (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) : Except String Unit := do
  if let .error why := ClassView.retainMipsRoles input out action then
    if a.ordinaryPathSet && ClassView.linuxMips32 input then
      if let some text := a.pathValue "--set-rpath" then
        if (previous input out text (if opts.forceRpath then 15 else 29)).isOk then return
    throw why


theorem previousCaller_success (a : FlagArgs) (opts : Options) (src dst : ByteArray) (action) :
    previousCaller a opts src dst action = .ok () → publishedMipsRoles a opts src dst action = .ok () := by
  intro accepted
  cases h : ClassView.retainMipsRoles src dst action with
  | ok u => cases u; exact previouslyAccepted _ _ _ _ _ h
  | error why =>
    by_cases test : (a.ordinaryPathSet && ClassView.linuxMips32 src) = true
    · cases k : a.pathValue "--set-rpath" with
      | none => simp [previousCaller,h,test,k,bind,Except.bind,pure,Except.pure,throw] at accepted
      | some text =>
        cases old : previous src dst text (if opts.forceRpath then 15 else 29) with
        | error e => simp [previousCaller,h,test,k,old,Except.isOk,Except.toBool,bind,Except.bind,pure,Except.pure,throw] at accepted
        | ok u =>
          cases u
          obtain ⟨ordinary,mips⟩ := Bool.and_eq_true_iff.mp test
          exact extensionAccepted _ _ _ _ _ _ _ h ordinary mips k (acceptsPrevious _ _ _ _ old)
    · simp [previousCaller,h,test,bind,Except.bind,pure,Except.pure,throw] at accepted
end ModeOnly
#print axioms ModeOnly.previousCaller_success
