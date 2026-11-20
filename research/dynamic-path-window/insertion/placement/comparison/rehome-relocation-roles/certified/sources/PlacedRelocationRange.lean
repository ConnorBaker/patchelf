import RehomeRangeTransport
import NamedPointAuthority
import SectionNumericGeometry
import SourceRetainedContext

namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations TypedGapInsertion
open UsefulConstruction GapInsertion SharedDocument NamedSectionTable

/-- This sufficient license compares independent source role ranges with planned
LOAD geometry and occupied PHT/DYNAMIC/pool/scalar locations. -/
def rehomeSpan
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (off len : Nat) : Bool :=
  let pairs := (sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17
  (List.range len).all fun i => numericPoint before pairs (versionLocations c).1 (versionLocations c).2 (off+i) none

theorem emit_span
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true src before mode path = .ok w)
    (fit : off+len ≤ src.size) (clear : rehomeSpan c off len = true) :
    ∀ i : Fin len, (w.emit src).byte (off+i.val) = src.byte (off+i.val) := by
  intro i
  have raw := List.all_eq_true.mp clear i.val (List.mem_range.mpr i.isLt)
  have allowed := source_point _ _ _ _ _ none raw
  rw [emit_wordAt]
  have h := i.isLt
  exact byte_of_authority c built _ _ (by omega) allowed

theorem emitted_relocation_range
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true src before mode path = .ok w)
    (r : RuntimeRoles.Range src before.image.order before.image.programs role)
    (mapping : mapped (RuntimeRoles.segments (ContextReads.sourcePrograms c)) r.extent.address r.extent.size = .ok r.extent.offset)
    (clear : rehomeSpan c r.extent.offset r.extent.size = true) :
    ∃ fresh, RuntimeRoles.readRange (w.emit src) before.image.order (ContextReads.sourcePrograms c)
      role r.extent.address r.extent.size = .ok fresh ∧ fresh.rows = r.rows := by
  apply readRange_programs r _ mapping _ (emit_span c built r.extent.fits clear)
  simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
end ElfDenotation.RelocationNames
