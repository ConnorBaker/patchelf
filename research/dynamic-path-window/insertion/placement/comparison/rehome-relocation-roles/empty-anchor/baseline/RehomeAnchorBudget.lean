import DerivedRehomeBudget
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedRelocations TypedGapInsertion GapInsertion UsefulConstruction NameOnly.RuntimeCore

theorem demand_budget (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps)
    (ready : demandReady c address n) :
    mappedApart (ContextReads.sourcePrograms c) (address+n*24) 24 (versionLocations c).1.offset
      ((versionLocations c).1.size-16) = true := by
  obtain ⟨extent,ok,next,lane,_⟩ := ready
  obtain ⟨atAddress,atSize⟩ := mapExtent_fields ok
  have mapped := extent.mapping
  rw [atAddress,atSize] at mapped
  simpa [mappedApart,next] using whole_slot c mapped lane

set_option linter.concreteInstances false
variable [QueryPolicy]

/-- Only a present empty role can add a numeric qualification to the previous
insertion read support and the original composed path/declared-symbol profile. -/
theorem budget_of_anchor (c : PlacementConditions true src b mode path rx rw relro dyn ri wi li di sym got ss ps)
    {r : Option (RuntimeRoles.Range src b.image.order b.image.programs role)}
    (range : ∀ x, r=some x → rangeReady c x)
    (queries : ∀ n ∈ ordinals (optionRows r), demandReady c address n)
    (empty : ∀ x, r=some x → x.extent.size=0 →
      RuntimeTrailingRemoval.Apart x.extent.offset 0 (versionLocations c).1.offset ((versionLocations c).1.size-16)) :
    groupBudget (ContextReads.sourcePrograms c) address (versionLocations c).1.offset ((versionLocations c).1.size-16)
      (roleGeometry r) = true := by
  cases r with
  | none => rfl
  | some x =>
    have ⟨new,bytes⟩ := range x rfl
    have gap : RuntimeTrailingRemoval.Apart x.extent.offset x.extent.size (versionLocations c).1.offset ((versionLocations c).1.size-16) := by
      by_cases z : x.extent.size=0
      · simpa only [z] using empty x rfl z
      · exact range_misses c bytes (Nat.pos_of_ne_zero z)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,List.all_eq_true.mpr fun n hn => demand_budget c (queries n (by simpa [optionRows] using hn))⟩
    simpa only [mappedApart,show segments (ContextReads.sourcePrograms c) = RuntimeRoles.segments (ContextReads.sourcePrograms c) from rfl,
      new,decide_eq_true_eq] using gap

/- Same byte-rooted mapper, its chosen virtual anchor, and the actual decoder.
An empty payload vacuously satisfies the backing-byte transport premise. -/
omit [QueryPolicy] in
theorem empty_range (r : RuntimeRoles.Range src order programs role) (empty : r.extent.size=0)
    (sameSize : dst.size=src.size) :
    ∃ present, RuntimeRoles.readRange dst order programs role r.extent.address r.extent.size = .ok present ∧
      roleGeometry (some present) = roleGeometry (some r) := by
  obtain ⟨present,read,equal⟩ := readRange_frame r sameSize (fun i => by have := i.isLt; omega)
  obtain ⟨address,size⟩ := readRange_fields read
  exact ⟨present,read,by simp [roleGeometry,address,size,equal]⟩
end ElfDenotation.RelocationNames
