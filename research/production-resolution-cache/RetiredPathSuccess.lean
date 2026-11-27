import RetiredPath

namespace RetiredPath
open Editor Editor.Header Editor.ResolutionNote ElfTheory

theorem attached {q : Option α} (h : q = some x) : q.attach = some ⟨x,h⟩ := Option.attach_eq_some _ _

/-- The fitting reader selects this slot from the intermediate's byte permissions. -/
private theorem fitting {b name : ByteArray} {force : Bool} {o : Removal.Original b}
    {s : PathFitting.Slot b name} (original : Removal.original? b = some o)
    (slot : PathFitting.acquire? b o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false = some spans)
    (geometry : OriginalFitting.Geometry force o s spans va len sons) (notes : OriginalFitting.NoteFrame b s.writes) :
    ∃ fit, OriginalFitting.source? b name force = some fit ∧ fit.val = s := by
  have ⟨vs,ls,_,_,_,_,_,_,_,_,_,_,ss,_⟩ := geometry
  simp [OriginalFitting.source?,original,attached slot,attached seen,vs,ls,ss]
  exact ⟨⟨geometry,notes⟩,OriginalFitting.fittingSource slot seen notes geometry⟩

/-- The existing slot's original-byte permissions imply the exact returned bytes
    even with additional original subscribers enrolled through both stages. -/
theorem from_source {mid : ByteArray} {o : Removal.Original src} {retired extra : List Area} (read : OccurrenceErase.interpret src = some m)
    (residual : state mid = OccurrenceErase.residual m) {roots : Option (PLift (PathTransport.OriginalReads o mid))}
    (rooted : roots.isSome) (zeros : ∀ a ∈ retired, a.bytes mid = (⟨Array.replicate a.len 0⟩ : ByteArray))
    (same : ∀ a ∈ extra, a.bytes mid = a.bytes src)
    (before : Addition.agreedPath? src = some old) (change : old ≠ name)
    (here : NeededRead.values o.rows (Addition.pathSelection force).tag = [i])
    (other : NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [])
    (names : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    {q : Removal.Original mid} {s : PathFitting.Slot mid name} (original : Removal.original? mid = some q)
    (slot : PathFitting.acquire? mid q (Addition.pathSelection force).tag name = some s)
    (enrolled : Addition.enrolled? q q.rows s.writes true false = some spans)
    (geometry : OriginalFitting.Geometry force q s spans va len sons) (notes : OriginalFitting.NoteFrame mid s.writes)
    (paid : (∀ a ∈ extra, a.stop ≤ mid.size) ∧ preserves mid extra s.writes) :
    (place? o mid name force read residual roots retired extra zeros same).map Subtype.val = some (emit mid s.writes) := by
  obtain ⟨⟨fit,hfit⟩,chosen,equal⟩ := fitting original slot enrolled geometry notes
  cases equal
  obtain ⟨⟨reads⟩,success⟩ := Option.isSome_iff_exists.mp rooted
  simp [place?,PathTransport.fittedKeepingAt?,attached before,success,here,chosen,change,other,names,paid]
  rw [dite_eq_left paid.1]; rfl

end RetiredPath
