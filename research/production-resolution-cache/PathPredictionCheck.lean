import DedicatedPathRoots
import OriginalFittingSource

namespace PathPredictionCheck
open Editor Editor.Header ElfTheory DedicatedSource
open scoped DedicatedPathRoots
open private fromE from DedicatedResources

/-- All witnesses are read from the original or computed intermediate. -/
structure Witness (o : Removal.Original src) (sec : OriginalTable src false) (pg : OriginalTable src true)
    (labels : Entry) (writes : Writes) (name : ByteArray) (force : Bool) (extra : List Area) (legacy := true) where
  strings : Entry
  link : Entry
  old : ByteArray
  index : Nat
  found : Section.Scope.lookup? (sec.rows,labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings)
  chosen : sec.rows[o.root.named.info]? = some link
  facts : DedicatedPathRoots.Facts o sec pg labels strings link
  bounds : ∀ a ∈ PathTransport.payloads o, a.stop ≤ src.size
  kept : preserves src (PathTransport.payloads o) writes
  before : Addition.agreedPath? src = some old
  change : old ≠ name
  here : NeededRead.values o.rows (Addition.pathSelection force).tag = [index]
  other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = []
  names : (Addition.pathSelection force).read o = some [[old],[old],[old]]
  mid : Removal.Original (emit src writes)
  slot : PathFitting.Slot (emit src writes) name
  spans : List Area
  va : Nat
  len : Nat
  sons : List (List ByteArray)
  orig : Removal.original? (emit src writes) = some mid
  chosenSlot : PathFitting.acquire? (emit src writes) mid (Addition.pathSelection force).tag name = some slot
  enrolled : Addition.enrolled? mid mid.rows slot.writes true false legacy = some spans
  geometry : OriginalFitting.Geometry force mid slot spans va len sons
  noteFrame : legacy = true → OriginalFitting.NoteFrame (emit src writes) slot.writes
  paid : (∀ a ∈ extra, a.stop ≤ (emit src writes).size) ∧ preserves (emit src writes) extra slot.writes

theorem Witness.notes {o : Removal.Original src} (w : Witness o sec pg labels writes name force extra) :
    OriginalFitting.NoteFrame (emit src writes) w.slot.writes := w.noteFrame rfl

def witness? (o : Removal.Original src) (sec : OriginalTable src false) (pg : OriginalTable src true)
    (labels : Entry) (writes : Writes) (name : ByteArray) (force : Bool) (extra : List Area) (legacy := true) :
    Option (Witness o sec pg labels writes name force extra legacy) := do
  let ⟨found,foundEq⟩ ← fromE (Section.Scope.lookup? (sec.rows,labels.file.bytes src) ".dynstr".toUTF8)
  let ⟨strings,strEq⟩ ← found.attach
  let ⟨link,chosen⟩ ← sec.rows[o.root.named.info]?.attach
  let ⟨old,before⟩ ← (Addition.agreedPath? src).attach
  let [i] := NeededRead.values o.rows (Addition.pathSelection force).tag | none
  let b := emit src writes
  let ⟨mid,orig⟩ ← (Removal.original? b).attach
  let ⟨s,slot⟩ ← (PathFitting.acquire? b mid (Addition.pathSelection force).tag name).attach
  let ⟨spans,enrolled⟩ ← (Addition.enrolled? mid mid.rows s.writes true false legacy).attach
  let [va] := NeededRead.values (Removal.key mid.rows) 5 | none
  let [len] := NeededRead.values (Removal.key mid.rows) 10 | none
  let sons ← Removal.roleNames 14 mid.tables mid.rows
  if h : DedicatedPathRoots.Facts o sec pg labels strings link ∧
      (∀ a ∈ PathTransport.payloads o, a.stop ≤ src.size) ∧ preserves src (PathTransport.payloads o) writes ∧
      old ≠ name ∧ NeededRead.values o.rows (Addition.pathSelection force).tag = [i] ∧
      NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [] ∧
      (Addition.pathSelection force).read o = some [[old],[old],[old]] ∧
      OriginalFitting.Geometry force mid s spans va len sons ∧ (legacy = true → OriginalFitting.NoteFrame b s.writes) ∧
      ((∀ a ∈ extra, a.stop ≤ b.size) ∧ preserves b extra s.writes) then
    have ⟨facts,bounds,kept,change,here,other,names,geometry,notes,paid⟩ := h
    return ⟨strings,link,old,i,foundEq.trans (congrArg Except.ok strEq),chosen,facts,bounds,kept,before,change,
      here,other,names,mid,s,spans,va,len,sons,orig,slot,enrolled,geometry,notes,paid⟩
  else none

end PathPredictionCheck
