import SelectedFrom
import SlotNameUse

open Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace DirectFitting

/-- The ordinary election enrolls the actual original resources. The source pool
and its first-NUL read may have a different origin from the path slot. -/
theorem selectedResource {src path : ByteArray} {slot : VersionSlot src}
    {defs : Option (SourceDefinitions src)}
    (chosen : exclusiveSlotAt? src e tv row defs (some path) = some (bounds,some slot)) :
    ∃ s rs, pathNameSource src = .ok (some s) ∧ versionResources src s = .ok rs ∧
      ∀ (pool : Span) i name, versionNameSpan pool i name ∈ rs → pool.pos+pool.len ≤ src.size →
        (StringTable.mk (pool.bytes src)).lookup i = some name →
        (StringTable.mk (pool.bytes (emit src [(slot.span,slot.bytes)]))).lookup i = some name := by
  obtain ⟨_,_,_,origin⟩ := fromSelection chosen
  obtain ⟨s,rs,source,resources,registered⟩ := origin.enrolled
  exact ⟨s,rs,source,resources,fun pool i name mem fits seen =>
    VersionNameUse.slot_retains slot pool i name fits seen (registered _ mem)⟩

#print axioms selectedResource
end DirectFitting
