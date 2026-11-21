import Admit
import Linked
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private def must (why : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why
deriving instance DecidableEq for ClassView.Section
private def choose (why : String) (x : Option α) : Except String {a // x=some a} :=
  match x with | none => .error why | some a => .ok ⟨a,rfl⟩
def originalNames (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) :
    Except String {area // NameSource v p m es area} := do
  let w := projected v p es
  let ⟨ns,ho⟩ ← choose "original name header" v.sections[v.names]?
  let ⟨ns',hn⟩ ← choose "derived name ordinal" w.sections[w.names]?
  let ⟨oldType⟩ ← must "original name pool" (ns.kind=3)
  let ⟨count⟩ ← must "source section count" (w.sections.size=v.sections.size)
  let ⟨labels⟩ ← must "source section name ordinals" (∀ i : Fin v.sections.size,
    (w.sections[i.val]'(Nat.lt_of_lt_of_eq i.isLt count.symm)).name=v.sections[i].name)
  let ⟨newType⟩ ← must "derived name section" (ns'.kind=3)
  let ⟨origin⟩ ← must "name table origin" (ns'.file=Surfaced p ns.file)
  let decFrame : Decidable (Frame p m es ns.file) := by
    unfold Frame Apart; infer_instance
  let ⟨frame⟩ ← @must "name bytes" _ decFrame
  return ⟨ns.file,⟨⟨ns,ho,oldType,rfl⟩,count,labels,⟨ns',hn,newType,origin⟩,frame⟩⟩

def selected (v : View) (p : PlacementImage) (es : List Assignment) (area : Span) (name : String)
    (s : ClassView.Section) : Except String (PLift (Selected v p es area name s)) := do
  let ⟨i,e⟩ ← choose name (v.sections.findIdx? (called (area.bytes p.staged) name))
  let ⟨h⟩ ← must "source-elected header fields" ((projected v p es).sections[i]?=some s)
  return ⟨⟨⟨i,e,h⟩⟩⟩
end Fields.Columns
