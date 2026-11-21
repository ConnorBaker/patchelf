import Runtime
import Witness
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private def must (why : String) (a : Prop) [Decidable a] : Except String (PLift a) :=
  if h : a then .ok ⟨h⟩ else .error why
private def onlyLoad (prog : Nat→Values) (count size va : Nat) (area : Span) :
    Option ((i : Fin count) × PLift (SoleMapping prog count size va area i)) :=
  (List.finRange count).findSome? fun (i : Fin count) =>
    if h : 0<area.len ∧ area.within size ∧ prog i .kind=1 ∧ prog i .address≤va ∧
      va+area.len≤prog i .address+min (prog i .fileSize) (prog i .memorySize) ∧
      prog i .offset+va-prog i .address=area.pos ∧
      ∀ j : Fin count, j≠i → prog j .kind≠1 ∨ prog j .address+prog j .memorySize≤va ∨ va+area.len≤prog j .address then
      have ⟨n,inside,kind,lo,hi,base,apart⟩ := h
      some ⟨i,⟨⟨n,inside,kind,lo,hi,base,apart⟩⟩⟩ else none

def direct (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (d : Span) (rows : Array Row) :
    Except String ((dy : Fin (projected v p es).segments.size) × (pi : Fin (projected v p es).segments.size) ×
      (di : Fin (projected v p es).segments.size) × PLift (Direct v p m es d rows dy pi di)) := do
  let w := projected v p es
  let n := p.staged.size+p.advance
  let k ← uniqueIndex v.segments (·.kind==2) "source DYNAMIC"
  let ⟨hk⟩ ← must "no surviving DYNAMIC ordinal" (k<w.segments.size)
  let dy : Fin w.segments.size := ⟨k,hk⟩
  let ⟨sel⟩ ← must "source-planned DYNAMIC types" ((uniqueIndex w.segments (·.kind==2) "runtime DYNAMIC").toOption=some dy.val)
  have pick : uniqueIndex w.segments (·.kind==2) "runtime DYNAMIC"=.ok dy.val := by
    cases e : uniqueIndex w.segments (·.kind==2) "runtime DYNAMIC" <;> simp_all [Except.toOption]
  let ⟨other⟩ ← must "other machine" (hdr p es .machine≠3)
  let some ⟨di,hd⟩ := onlyLoad (progs v p es) w.segments.size n (progs v p es dy .address) d |
    throw "DYNAMIC has no single original LOAD"
  let some ⟨pi,hp⟩ := onlyLoad (progs v p es) w.segments.size n m.addr m.file |
    throw "pool has no single original LOAD"
  let ⟨vals⟩ ← must "source dynamic coordinates" (progs v p es dy .fileSize=d.len ∧ progs v p es dy .offset=d.pos ∧
    rows.filter (fun r => r.1==5)=#[(5,m.addr)] ∧ rows.filter (fun r => r.1==10)=#[(10,m.file.len)])
  have ⟨sz,off,tab,n⟩ := vals
  return ⟨dy,pi,di,⟨⟨other,pick,hd.down,sz,off,tab,n,hp.down⟩⟩⟩
end Fields.Columns
