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
    (profile : (one text xs && old.all (fun (_,rs) => rs.all (fun (_,rows) => one text rows)) &&
      old.any (fun (_,rs) => rs.any (fun (_,rows) => paths rows != paths xs))) = true)
    (linked : ys = retag tag xs) (mapped : fresh = old.map (fun (page,rs) =>
      (page,rs.map (fun (debug,rows) => (debug,retag tag rows))))) :
    mipsModePublication src dst text tag = .ok () := by
  simp only [mipsModePublication,s,t,l,r,p,q,bind,Except.bind]
  simp only [one,paths,retag] at profile linked mapped
  simp [profile,linked,mapped,need,pure,Except.pure]
end ModeOnly
#print axioms ModeOnly.publicationOfReads
