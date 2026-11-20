import PhysicalSlot
import ReferenceCover
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI NixReference
namespace Patchelf.Research.FittingSlot

/-- Original typed fitting resources, original byte authority and source-computed
reference resources imply the actual typed row-replacement result. -/
theorem Wire.references (a : Accepted src text e opts.forceRpath) (wire : Wire a)
    (valid : Licensed src a.words reads) (covered : Covered src a.words obsolete [])
    (width : live.size = 32)
    (intentional : query (rewritePathRange (a.span.bytes src) 0 (a.stop-a.start) text) live = true) :
    ∃ out, replacePathRowsBytes opts src e text = .ok (.bytes out) ∧
      query out obsolete = false ∧ query out live = true ∧
      ∀ area ∈ reads, area.bytes out = area.bytes src := by
  refine ⟨emit src a.words,wire.ordinary a,absent ⟨valid.1,by simp⟩ covered,?_,?_⟩
  · exact planned_query (area := a.span) (bytes := rewritePathRange (a.span.bytes src) 0 (a.stop-a.start) text) width valid (by simp [Accepted.words]) intentional
  · exact fun _ member => emit_read valid member
end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Wire.references
