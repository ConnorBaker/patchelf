import Activation
import Selected
import Word
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache
namespace DormantReview

/-- The source projection itself establishes the requested descriptor and elects the
    list of protected NOTE windows. Scalar/table transport is factored below. -/
theorem from_transport {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    (plan : dormant src e idx desc = .ok (v,p))
    (license : ∀ areas, runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas →
      StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: areas.map (·.area)))
    (tables : ClassView.view (StoredNeeded.emit src (p.writes v)) = .ok v)
    (fields : ∀ j slot, v.format.field (StoredNeeded.emit src (p.writes v)) v.format.program (v.phBase j) slot =
      activatedProgram v src p.row p.size j slot) :
    ∃ out, reactivate src e idx desc = .ok out ∧
      (ClassView.view out >>= (·.runtimeCacheNotes out)) = .ok [p.note] ∧ p.note.descriptor.bytes out = desc := by
  obtain ⟨_,areas, proj, ns, want⟩ := selected plan
  exact activate_of_scalar plan proj ns want (license _ proj) tables fields

#print axioms from_transport
#print axioms emitted_scalar
end DormantReview
