import Combined
import Fields
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache
open Patchelf.Elf.ClassView.DormantFrame
namespace DormantReview

/-- Each premise is evaluated on the input or the semantic program projection on that input.
    The request is the exact sequence of descriptor bytes. The source selection finds its owner. -/
theorem useful {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    (plan : dormant src e idx desc = .ok (v,p))
    (format : identify src = .ok v.format) (le64 : v.format = ⟨true,false⟩)
    (fits : p.size < 2^64)
    (headers : StoredNeeded.Licensed src (p.writes v) (footprint src v.format))
    (windows : ∀ areas, runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas →
      StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: areas.map (·.area))) :
    ∃ out, reactivate src e idx desc = .ok out ∧
      (ClassView.view out >>= (·.runtimeCacheNotes out)) = .ok [p.note] ∧ p.note.descriptor.bytes out = desc := by
  apply from_transport plan windows
  · exact (view_emit_footprint src (p.writes v) v.format format headers).trans (selected plan).1
  · exact program_override le64 fits headers

#print axioms useful
end DormantReview
