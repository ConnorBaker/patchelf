import ScalarProgramFields
import GapLoadGeometry
import GapLoadDesired
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapLoadDesired GapLoadGeometry

/-- Source compatibility on exactly the reader's columns implies emitted LOAD geometry. -/
theorem scalar_load_shape (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (rw rx : Program) (wi ri backing poolSize : Nat) (memory : Bool)
    (rwSize : rw.fileSize.val+backing < 256^8)
    (rxSize : rx.fileSize.val+poolSize < 256^8)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        assignments (loadColumns memory (item.1.kind.val == 1))
        (loadDesired rw rx wi ri backing poolSize item)) :
    List.Forall₂ (LoadShape rw rx wi ri backing poolSize) before.image.programs.zipIdx
      (scalarProgramRows source before.image.order before.image.header assignments) := by
  have fields := scalar_programs_load_fields before assignments
    (loadDesired rw rx wi ri backing poolSize) memory (fun _ _ => loadDesired_kind) compatible
  apply List.Forall₂.imp _ fields
  rintro item actual ⟨kind,fields⟩
  refine ⟨kind,?_⟩
  intro load
  obtain ⟨address,offset,size,_⟩ := fields load
  rw [address,offset,size]
  exact loadDesired_mapping_fields load rwSize rxSize

end ElfDenotation.GapInsertion
