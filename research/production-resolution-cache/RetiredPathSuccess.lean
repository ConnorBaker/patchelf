import RetiredPath

namespace RetiredPath
open Editor Editor.Header Editor.ResolutionNote ElfTheory

theorem attached {q : Option α} (h : q = some x) : q.attach = some ⟨x,h⟩ := Option.attach_eq_some _ _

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
  obtain ⟨⟨fit,hfit⟩,chosen,equal⟩ := OriginalFitting.sourceWith?_slot original slot enrolled geometry (path := true) (fun _ => notes)
  cases equal
  obtain ⟨⟨reads⟩,success⟩ := Option.isSome_iff_exists.mp rooted
  simp [place?,PathTransport.fittedKeepingAt?,PathTransport.placement?,attached before,success,here,chosen,change,other,names,paid]
  rw [dite_eq_left paid.1]; rfl

end RetiredPath
