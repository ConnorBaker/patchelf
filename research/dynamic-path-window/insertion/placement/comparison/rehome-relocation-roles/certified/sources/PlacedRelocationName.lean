import PlacedRelocationRange
import RelocationNameLane
import NamedPoolWindow

namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation TypedGapInsertion
open UsefulConstruction GapInsertion SharedDocument NamedSectionTable NameOnly.RuntimeCore

/-- Statically declared symbol count never enters this observation. Mapping
and readCell must cover 24 bytes; its leading four and the relocated name
determine the projected Name even when the other twenty change. -/
theorem placed_name
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true src before mode path = .ok w)
    (read : readCell src before.image.order before.image.dynamic.pool.offset before.image.dynamic.pool.size off = .ok cell)
    (fit : off+24 ≤ src.size) (clear : rehomeSpan c off 4 = true) :
    ∃ fresh, readCell (w.emit src) before.image.order (versionLocations c).2.offset
      (versionLocations c).2.size off = .ok fresh ∧ fresh.semanticName = cell.semanticName := by
  have size : (w.emit src).size = src.size := by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
  apply name_lane src (w.emit src) _ _ _ _ _ _ _ cell read (by omega)
    (emit_span c built (by omega) clear)
  apply readText_shift src (w.emit src) _ _ _ _ _ _
  · exact LocalRoles.VersionNeed.Reconstruction.readText_complete _ _ _ _ _ (readCell_observed read).2
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp c.poolPrefixBounds).1
  · rw [size]; exact PoolLoadMapping.pool_fits c
  · exact copied_pool c w built
end ElfDenotation.RelocationNames
