import PlacedRemovalBudget
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec LocalRoles RoleCore RuntimeSymbolBindings RuntimeTrailingRemoval
open TypedRelocations TypedGapInsertion GapInsertion SharedLoadGeometry NameOnly.RuntimeCore
open NamedSectionTable UsefulConstruction

theorem point_misses (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps)
    (available : rehomeSpan c off count = true) (i : Nat) (bound : i < count) :
    off+i < (versionLocations c).1.offset ∨ (versionLocations c).1.offset+(versionLocations c).1.size ≤ off+i := by
  have p := List.all_eq_true.mp available i (List.mem_range.mpr bound)
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).1).2)

private theorem span_gap {start width off count : Nat} (has : 0<width) (positive : 0<count)
    (all : ∀ i<count, off+i<start ∨ start+width ≤ off+i) : Apart off count start (width-16) := by
  have first := all 0 positive
  by_cases far : off+count ≤ start
  · exact Or.inl far
  rcases first with left|right
  · have h := all (start-off) (by omega)
    omega
  · exact Or.inr (by omega)

private theorem gap_pos (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps) :
    0 < (versionLocations c).1.size := by
  change 0 < (_+1)*16
  omega

theorem range_misses (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps)
    (available : rehomeSpan c off count = true) (positive : 0<count) :
    Apart off count (versionLocations c).1.offset ((versionLocations c).1.size-16) :=
  span_gap (gap_pos c) positive (point_misses c available)

/-- Source LOAD ownership plus protection of the first byte implies the whole
mapped positive-width slot clears the future removal span. -/
theorem whole_slot (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps)
    (source : mapped (segments b.image.programs) address 24 = .ok off)
    (lane : rehomeSpan c off 4 = true) :
    Apart off 24 (versionLocations c).1.offset ((versionLocations c).1.size-16) := by
  obtain ⟨row,member,serves⟩ := mapped_has_candidate _ source
  have only := mapped_unique_owner source member serves
  rw [mapped_offsets,mappingOffsets,only] at source
  have origin : row.offset.val+(address-row.address.val) = off := Except.ok.inj source
  have values : row.kind.val=1 ∧ row.address.val ≤ address ∧ address+24 ≤ row.address.val+row.fileSize.val := by
    simpa [candidate,and_assoc] using serves
  have first := point_misses c lane 0 (by decide)
  simp only [Nat.add_zero] at first
  let start := (versionLocations c).1.offset
  let width := (versionLocations c).1.size
  change off < start ∨ start+width ≤ off at first
  change Apart off 24 start (width-16)
  rcases first with before|after
  · have rwBound : start ≤ rw.offset.val := Nat.sub_le _ _
    have different : row ≠ rw := by intro eq; subst row; omega
    have relroIs := (GapSourceGeometry.selected_mem (test:= fun p => p.kind.val == 0x6474e552) c.relroSelected).2
    have relroKind : relro.kind.val = 0x6474e552 := by simpa using relroIs
    have other : row ≠ relro := by intro eq; subst row; omega
    have windows := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp c.fileWindows row member)).2
    have clear : GapInsertion.apart start width row.offset.val row.fileSize.val = true := by
      split at windows
      · simpa [different,other] using windows
      · exact windows
    change decide (min (start+width) (row.offset.val+row.fileSize.val) ≤ max start row.offset.val) = true at clear
    have ⟨_,va,cap⟩ := values
    have addr : row.offset.val ≤ off := by omega
    have small : row.offset.val ≤ start := by omega
    have separated := of_decide_eq_true clear
    rw [max_eq_left small,min_le_iff] at separated
    have positive : 0 < width := gap_pos c
    exact Or.inl (by rcases separated with endBefore|areaBefore <;> omega)
  · exact Or.inr (by omega)

end ElfDenotation.RelocationNames
