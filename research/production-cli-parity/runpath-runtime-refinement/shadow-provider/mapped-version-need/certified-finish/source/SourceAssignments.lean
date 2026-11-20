import RepairWords
import Patchelf.Elf.NeededReplacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedRequirements Patchelf.Elf.StoredNeeded
namespace RepairProbe

private def readOK (r : Except String α) : Except String {x // r = .ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
private def present (o : Option α) (e : String) : Except String {x // o = some x} :=
  match o with | some x => .ok ⟨x,rfl⟩ | none => .error e
private def only (xs : List α) : Except String {x // xs = [x]} :=
  match xs with | [x] => .ok ⟨x,rfl⟩ | _ => .error "expected one requirement per role"
private def two (xs : List α) : Except String {x : α × α // xs = [x.1,x.2]} :=
  match xs with | [x,y] => .ok ⟨(x,y),rfl⟩ | _ => .error "expected main and opened roles"

private def choose (v : View) (os : List Nat) (pairs : List Names) (a b : Entry) :
    Except String {c // WordChoice v os pairs a b c} := do
  let x := wanted pairs a
  let ⟨c,h⟩ ← present (b.site.choose (x,x)) "no common provider index"
  let s := b.site.word
  if g : (a.requirement == b.requirement) = true ∧ (x == b.provider) = false ∧
      (v.exclusive s && !v.ehdr.overlaps s && !v.sht.overlaps s && !v.pht.overlaps s &&
        os.all (fun p => !(Span.mk p v.pht.len).overlaps s)) = true then
    return ⟨c,⟨g.1,g.2.1,g.2.2,h⟩⟩
  else throw "provider word change outside the clear-word profile"

structure Plan (src candidate : ByteArray) (pairs : List Names) where
  words : Words
  sourceView : View
  view : View
  layers : List LoadPages
  main : Nat
  opened : Nat
  old : List (List Entry)
  source : ClassView.view src = .ok sourceView
  selected : ClassView.view candidate = .ok view
  pages : view.i386Pages candidate = some layers
  roles : view.i386ProgramRoles candidate layers = .ok [main,opened]
  before : MappedRequirements.roles sourceView src = .ok old
  repair : MappedRequirements.repair src candidate pairs = MappedVersym.restore src (emit candidate words)

def plan (src candidate : ByteArray) (pairs : List Names) : Except String (Plan src candidate pairs) := do
  let ⟨sv,sh⟩ ← readOK (view src)
  let ⟨v,dh⟩ ← readOK (view candidate)
  let ⟨ls,world⟩ ← present (v.i386Pages candidate) "i386 candidate required"
  let ⟨origins,oe⟩ ← readOK (v.i386ProgramRoles candidate ls)
  let ⟨(p,q),os⟩ ← two origins
  let ⟨olds,be⟩ ← readOK (roles sv src)
  let ⟨(first,second),shape⟩ ← two olds
  let ⟨a,ma⟩ ← only first
  let ⟨b,op⟩ ← only second
  let ⟨us,mr⟩ ← readOK (atRole v candidate ls p)
  let ⟨u,us_eq⟩ ← only us
  let ⟨ws,wr⟩ ← readOK (atRole v candidate ls q)
  let ⟨w,ws_eq⟩ ← only ws
  let ⟨c,l⟩ ← choose v [p,q] pairs a u
  let ⟨d,r⟩ ← choose v [p,q] pairs b w
  return ⟨_,sv,v,ls,p,q,olds,sh,dh,world,oe.trans (congrArg Except.ok os),be,by
    apply repair_two sh dh world (oe.trans (congrArg Except.ok os)) _ (mr.trans (congrArg Except.ok us_eq))
      (wr.trans (congrArg Except.ok ws_eq)) l r
    simpa only [shape,ma,op] using be⟩

def assignments (src candidate : ByteArray) (pairs : List Names) :
    Except String {ws : Words // repair src candidate pairs = MappedVersym.restore src (emit candidate ws)} := do
  let r ← plan src candidate pairs
  return ⟨r.words,r.repair⟩

end RepairProbe
