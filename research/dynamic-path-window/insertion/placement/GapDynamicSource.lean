import GapSourceGeometry
import GapDynamicSourceMapping
namespace ElfDenotation.GapDynamicSource
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore GapInsertion GapExpectedPrograms
/-- Actual source applicability implies successful interpretation of the new positive
DYNAMIC extent under the expected program rows. No emitted-table equality is assumed. -/
theorem map_new_dynamic
    (h : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ extent : Extent source (rows rx rw relro ri wi li di
        (requestedPoolSize before mode path) (requestedDynamicSize before mode path) before.image.programs),
      mapExtent source _ (rw.address.val-requestedDynamicSize before mode path)
        (requestedDynamicSize before mode path) = .ok extent ∧
      extent.offset = rw.offset.val-requestedDynamicSize before mode path := by
  exact GapDynamicSourceMapping.dynamic_extent source before.image.programs rx rw relro ri wi li di
    (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
    h.rwSelected (GapSourceGeometry.rxAt h) (GapSourceGeometry.otherRoles h)
    (GapSourceGeometry.source_load_sizes before) (GapSourceGeometry.memoryGap h)
    (GapSourceGeometry.poolGap h) GapSourceGeometry.dynamicPositive (GapSourceGeometry.addressRoom h)
    (GapSourceGeometry.rwSize h) (GapSourceGeometry.rxSize h) (GapSourceGeometry.dynamicFits h)
end ElfDenotation.GapDynamicSource
