import ClaimedOverlay
import ScalarProgramMeaning
import GapSourceGeometry
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

/-- These seventeen writes lie inside the selected PHT. Later writes may also alias that table. -/
theorem first_seventeen_support
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∀ pair ∈ (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).take 17,
      before.image.header.phoff.val ≤ pair.1 ∧
        pair.1+8 ≤ before.image.header.phoff.val+before.image.header.phnum.val*56 := by
  have bound {p : Program} {i : Nat} {test : Program → Bool}
      (h : before.image.programs.zipIdx.filter (fun (p,_) => test p) = [(p,i)]) :
      i < before.image.header.phnum.val := by
    rw [source_program_count before]
    simpa using (List.mem_zipIdx (GapSourceGeometry.selected_mem h).1).2.1
  have a := bound (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected
  have b := bound (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have e := bound (test := fun p => p.kind.val == 0x6474e552) c.relroSelected
  have f := bound (test := fun p => p.kind.val == 2) c.dynamicSelected
  intro pair mem
  simp only [sourceFields,patchesWithBacking,List.take_succ_cons,List.take_zero,List.mem_cons,
    List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst pair <;> dsimp only <;> omega

end ElfDenotation.GapInsertion
