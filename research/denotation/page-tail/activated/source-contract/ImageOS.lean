import Image
import OrderedPayload
open Patchelf Elf ClassView StoredRunpath StoredNeeded MappedPathSet PoolSource I386Image
namespace ImagePublic
open Moved.Publication

/-- The changed LOAD and section tables are read from the assignment model.
    Only enrolled OS records and their observed bytes must agree. -/
def payloads (r : Moved.Image src) : E (PLift (∃ a b, osPathPayloads src=.ok a ∧
    osPathPayloads r.clean=.ok b ∧ (a == b)=true)) := do
  let ⟨v,h⟩ ← getRead (view src)
  let m := r.model r.before.view.format
  let ⟨g⟩ ← m.enroll
  let ps := v.segments.toList.filter osPayload
  let ⟨same⟩ ← demand (selectors v.segments.toList=selectors m.v.segments.toList) "changed ordered OS program records"
  let ⟨kept⟩ ← demand (∀ p ∈ ps, p.file.within src.size=true ∧ p.file.bytes src=r.file.window p.file)
    "OS-specific program payload outside file or changed by assignments"
  have dst : view r.clean=.ok m.v := (r.modelOut _ ▸ m.parsed g)
  have size : src.size=r.clean.size := by rw [r.clean_eq,emit_size]
  return ⟨aligned h dst same size (by simpa only [r.fileActual] using kept)⟩
end ImagePublic
