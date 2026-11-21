import ObjectGuard
import Admit
open Patchelf Elf ClassView Fields Columns
namespace Fields.Objects
private instance (f a j b) : Decidable (Permits f a j b) := by unfold Permits; infer_instance
private instance (p m es q) : Decidable (Window p m es q) := by unfold Window; infer_instance
private instance (src p m es q) : Decidable (Filed src p m es q) := by unfold Filed; infer_instance
private instance (src p m es l r s) : Decidable (Memory src p m es l r s) := by
  unfold Memory; split <;> try infer_instance
  cases pageOrigin l s <;> infer_instance
def fileRight (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment) (o : ObjectLocation) :=
  match o.file with | none => True | some q => Filed src p m es q
private instance (src p m es o) : Decidable (fileRight src p m es o) := by
  unfold fileRight; cases o.file <;> infer_instance
deriving instance DecidableEq for ObjectLocation
private def demand (s : String) (P : Prop) [Decidable P] : Except String (PLift P) :=
  if yes : P then .ok ⟨yes⟩ else .error s
private def marked (x : Except String α) : Except String {a // x=.ok a} :=
  match x with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e

def locationsReady (p : PlacementImage) (m : Move) (es : List Assignment) (w : View) :
    Except String (PLift (LocationRights p m es w)) := do
  let ⟨headers⟩ ← demand "object section header support" (∀ i : Fin w.sections.size,
    RecordAt p m es p.format.sectionTable (prior p (w.shBase i)) (w.shBase i))
  let ⟨syms⟩ ← demand "object symbol field support" (∀ a∈ w.sections.zipIdx.toList, a.1.kind=2 ∨ a.1.kind=11 →
    ∀ j : Fin (a.1.file.len/p.format.symbol.size), let pos := a.1.file.pos+j.val*p.format.symbol.size
      RecordAt p m es p.format.symbol (prior p pos) pos)
  return ⟨⟨headers,fun t i ht kind => syms (t,i) (Array.mem_toList_iff.mpr ht) kind⟩⟩

private def pairs (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (os : List ObjectLocation) : (l r : List World) → Except String (PLift (PagePairs src p m es os l r))
  | [],[] => pure ⟨trivial⟩
  | a::as,b::bs => do
    let ⟨pg⟩ ← demand "object page size" (a.1=b.1)
    let ⟨rights⟩ ← demand "object mapped-byte support" (∀ o∈os, Memory src p m es a.2.1 b.2.1 o.memory)
    let ⟨tail⟩ ← pairs src p m es os as bs
    return ⟨⟨pg,rights,tail⟩⟩
  | _,_ => throw "different object page cardinality"

def original (src : ByteArray) (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) : Except String
    {values // mipsPathObjects src=.ok values ∧ ∀ out, p.emit=.ok out → mipsPathObjects out=.ok values} := do
  let ⟨old,opened⟩ ← marked (view src)
  let ⟨os,loc⟩ ← marked (objectLocations old src)
  let w := projected v p es
  let ⟨rights⟩ ← locationsReady p m es w
  let ⟨locOut,planned⟩ ← marked (plannedLocations v p es)
  let ⟨movedLoc⟩ ← demand "original object identities or file transport differ" (locOut=os.map (moved p))
  let ⟨checked⟩ ← demand "object file-byte support" (∀ o∈os, fileRight src p m es o)
  have files : ∀ o∈os, ∀ q, o.file=some q → Filed src p m es q := by
    intro o ho q eq
    simpa [fileRight,eq] using checked o ho
  let ⟨before,oldPages⟩ ← marked (phtWorlds old (fun i => old.format.field src old.format.program (old.phBase i)) .both)
  let ⟨after,sched⟩ ← marked (phtWorlds w (progs v p es) .both)
  let ⟨page⟩ ← pairs src p m es os before after
  let ⟨vs,seen⟩ ← marked (before.mapM (observePage old src os))
  have read : mipsPathObjects src=.ok vs := by
    unfold mipsPathObjects
    rw [opened]; simp only [bind,Except.bind,loc,oldPages]; exact seen
  return ⟨vs,read,fun out em => guard src old v p m es hp g em opened loc
    (movedLoc ▸ planned) rights oldPages sched files page read⟩
private local instance : ReflBEq ByteArray := ⟨fun {a} => by
  cases a with | mk data => exact beq_self_eq_true data⟩

theorem check {src out : ByteArray} (before : mipsPathObjects src=.ok vs) (after : mipsPathObjects out=.ok vs) :
    (do need ((← mipsPathObjects src) == (← mipsPathObjects out)) "MIPS initial object value changed")=.ok () := by
  simp [before,after,need,bind,Except.bind,pure,Except.pure]

end Fields.Objects
#print axioms Fields.Objects.original

#print axioms Fields.Objects.check
