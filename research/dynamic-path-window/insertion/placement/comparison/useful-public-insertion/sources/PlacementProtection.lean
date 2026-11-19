import SourceProtection
import PrefixProtected
import ProtectedPlacement

namespace ElfDenotation.PageRehome
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapInsertion

private theorem distinct_indices {xs : List Program}
    (a : (x,i) ∈ xs.zipIdx) (b : (y,j) ∈ xs.zipIdx) (kinds : x.kind ≠ y.kind) : i ≠ j := by
  rintro rfl
  have same := (List.mk_mem_zipIdx_iff_getElem?.mp a).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp b)
  exact kinds (congrArg (fun p : Program => p.kind) (Option.some.inj same))

/-- The old file's own successful protection observation already bounds reusable interior.
No additional cap on the writer's interior or extra source guard is needed for the rounded end. -/
theorem source_covers_chosen_table
    (c : PlacementConditions true source doc mode path rx rw relro dyn ri wi li di sym got ss ps)
    (observed : InsertionContext.observe source doc watch = .ok observation) :
    let width := requestedDynamicSize doc mode path
    let backing := sourceBacking true source doc mode path rw relro wi li
    tableCovered rw.address.val relro.memorySize.val width backing := by
  intro width backing
  obtain ⟨positive,starts,stop⟩ := placement_source_protection c observed
  have d := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) c.dynamicSelected
  have w := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 1 && p.flags.val == 6) c.rwSelected
  have r := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 0x6474e552) c.relroSelected
  have dk : dyn.kind.val = 2 := by simpa using d.2
  have wk : rw.kind.val = 1 ∧ rw.flags.val = 6 := by simpa using w.2
  have rk : relro.kind.val = 0x6474e552 := by simpa using r.2
  have bound := prefixSlack_le_program_start (source := source) (relro := relro) (size := width) d.1
    (distinct_indices d.1 w.1 (by grind)) (distinct_indices d.1 r.1 (by grind)) starts positive
  have lower := AlignedBacking.interior_bound (address := rw.address.val) (size := width)
    (inside := prefixSlack source doc.image rw relro wi li width)
    (alignment := SectionVersions.field doc.image.layout.sectionRow .alignment)
  change width-backing ≤ _ at lower
  have aff := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at aff
  have room : backing ≤ rw.address.val := aff.1.1.1.1.2
  have same : relro.address.val = rw.address.val := aff.1.2
  rw [same] at stop
  unfold tableCovered
  rw [RoundedCoverage.registered_coverage]
  have endEq : rw.address.val-backing+(relro.memorySize.val+backing) =
      rw.address.val+relro.memorySize.val := by omega
  rw [endEq]
  exact ⟨Nat.le_refl _,by omega⟩

end ElfDenotation.PageRehome
