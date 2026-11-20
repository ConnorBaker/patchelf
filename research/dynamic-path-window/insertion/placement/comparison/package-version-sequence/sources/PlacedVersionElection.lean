import PlacedPackageVersions
import PlacedPublicQueries
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames RuntimeSymbolBindings DirectBoundary
open NameOnly.RuntimeCore NamedSectionTable SharedDocument

/-- The numerical role test on the two source-planned tables. No emitted
bytes, target reader, source code stream or future write appears here. -/
def planned
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (f : Family) :=
  let (d,p) := versionLocations c
  elect src.size (ContextReads.sourcePrograms c) (ownedRows before d p) f.tags.2.2
    (selector before.image.dynamic.rows f.tags.1) (selector before.image.dynamic.rows f.tags.2.1)
    (.ok (some p.address)) (.ok (some p.size))

def license
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (f : Family) (old : Option Areas) :=
  old.all (copyable c) && decide (planned c f = .ok (old.map (movedArea (poolWindow (versionLocations c).2))))

def available
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (f : Family) : Bool := match fromRows src.size (ofBoundary before) before.image.sections.rows f with
  | .ok old => license c f old
  | .error _ => false

theorem available_facts
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (f : Family) (accept : available c f = true) :
    ∃ old, fromRows src.size (ofBoundary before) before.image.sections.rows f = .ok old ∧
      old.all (copyable c) = true ∧
      planned c f = .ok (old.map (movedArea (poolWindow (versionLocations c).2))) := by
  unfold available at accept
  split at accept
  · next old h => exact ⟨old,h,by simpa only [license,Bool.and_eq_true,decide_eq_true_eq] using accept⟩
  · cases accept

theorem boundary_input (b : Boundary src) : readInput src = .ok (ofBoundary b) := by
  have stages := source_row_stages b
  exact of_reads stages.1 b.programsRead b.image.layout.programSelected stages.2.1

theorem boundary_sections (b : Boundary src) :
    SectionVersions.readSections src b.image.order b.image.header = .ok b.image.sections.rows := by
  obtain ⟨table,_,same⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages b).2.2
  simpa only [same] using table.rowsObserved

theorem realized_election
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (b : Boundary dst) (size : dst.size = src.size)
    (psEq : b.image.programs = ContextReads.sourcePrograms c)
    (sht : b.image.sections.rows = ownedRows before (versionLocations c).1 (versionLocations c).2)
    (pool : b.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩)
    (tags : ∀ tag, tag≠15 ∧ tag≠29 → tag≠5 ∧ tag≠10 →
      selector b.image.dynamic.rows tag = selector before.image.dynamic.rows tag)
    (f : Family) :
    fromRows dst.size (ofBoundary b) b.image.sections.rows f = planned c f := by
  have observed := SharedDynamicFormat.decodePool_selected
    ((SharedDynamicFormat.decode_sound _ (OrderedDynamicDecode.source_dynamic b)).2.1)
  have pa := required_selected observed.1
  have sz := required_selected observed.2.1
  rw [pool] at pa sz
  change selector b.image.dynamic.rows 5 = .ok (some (versionLocations c).2.address) at pa
  change selector b.image.dynamic.rows 10 = .ok (some (versionLocations c).2.size) at sz
  cases f <;>
    simp only [fromRows,ofBoundary,Family.tags,planned,size,psEq,sht,
      tags _ (by decide : (0x6ffffffe:Nat)≠15 ∧ _≠29) (by decide),
      tags _ (by decide : (0x6fffffff:Nat)≠15 ∧ _≠29) (by decide),
      tags _ (by decide : (0x6ffffffc:Nat)≠15 ∧ _≠29) (by decide),
      tags _ (by decide : (0x6ffffffd:Nat)≠15 ∧ _≠29) (by decide),pa,sz]
end ElfDenotation.PackageVersions
