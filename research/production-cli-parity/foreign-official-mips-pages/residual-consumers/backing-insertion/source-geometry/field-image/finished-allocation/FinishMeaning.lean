import SourceLayout
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
def keptKind (k : Nat) :=
  k != 0 && k != 1 && k != 2 && k != 3 && k != 6 && k != 0x6474e552
abbrev changed (refs : Array (Nat × ByteArray)) (text : ByteArray) :=
  refs.map fun x => if x.1==15 || x.1==29 then (15,text) else (x.1,x.2)
def Opaque (v w : View) (src out : ByteArray) :=
  ∀ i : Fin v.segments.size, keptKind v.segments[i].kind=true →
    ∃ new, w.segments[i]?=some new ∧ v.segments[i].file.bytes src=new.file.bytes out

/-- Direct elimination rule for the actual finishing continuation. Intermediate
readings here are supplied by the source-qualified field/image theorems. -/
abbrev visibleText (s : ByteArray) := (StringTable.findNullFrom s 0 0).getD s
def Finishes (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (finish : ByteArray → Except String ByteArray) :=
  ∀ (w : View) (out : ByteArray), view out=.ok w → repairMipsRldMap o.v b w out=.ok out →
    w.dynamicStrings out=.ok (changed refs (visibleText text)) →
    requestedCString out ((o.move b text).file.pos+o.pool.file.len) text=.ok (visibleText text) →
    runtimeStrings w out=.ok (changed refs (visibleText text)) → Opaque o.v w b out → finish out=.ok out
private theorem range_unit (n : Nat) (step : Nat → Unit → Except String (ForInStep Unit))
    (good : ∀ i : Fin n, step i ()=.ok (.yield ())) : forIn [:n] () step=.ok () := by
  obtain ⟨q,ok,_⟩ := rangeOk n step (fun _ => True) (fun i _ _ => ⟨(),good i,trivial⟩) () trivial
  cases q; exact ok
deriving instance ReflBEq for ByteArray
theorem opaqueBytes (v w : View) (src out : ByteArray) (h : Opaque v w src out) :
    (forIn [:v.segments.size] () fun i _ => do
      let some old := v.segments[i]? | throw "source segment"
      if keptKind old.kind then
        let some new := w.segments[i]? | throw "target segment"
        need (old.file.bytes src == new.file.bytes out) "retained segment bytes differ"
      return ForInStep.yield () : Except String Unit)=.ok () := by
  apply range_unit
  intro i
  rw [Array.getElem?_eq_getElem i.isLt]
  by_cases watched : keptKind v.segments[i].kind=true
  · obtain ⟨new,elected,same⟩ := h i watched
    change keptKind v.segments[i.val].kind=true at watched
    change w.segments[i.val]?=some new at elected
    simp only [watched,ite_true,elected]
    have eq : (v.segments[i].file.bytes src == new.file.bytes out)=true := by
      rw [same]; exact beq_self_eq_true _
    change (v.segments[i.val].file.bytes src == new.file.bytes out)=true at eq
    rw [eq]; rfl
  · change ¬ (keptKind v.segments[i.val].kind=true) at watched
    simp only [if_neg watched]; rfl
end Patchelf.Research.Growth
