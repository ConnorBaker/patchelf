import NamedVersionResources
import GNURoleQuery
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction UsefulSuccess GapInsertion

def SysVQuery (source : Buffer) (before : DirectBoundary.Boundary source) (width : Nat) : Prop :=
  width = 8 ∨ ∃ offset h, SelectedHash.readSysVHeader source before.image = .ok (some (offset,h)) ∧
    width = 8+h.buckets.toNat*4+h.count.toNat*4

def GNUQuery (source : Buffer) (before : DirectBoundary.Boundary source) (width : Nat) : Prop :=
  width = 16 ∨ ∃ offset h, SelectedHash.readGNUHeader source before.image = .ok (some (offset,h)) ∧
    width = 16+h.bloomCount.toNat*8+h.buckets.toNat*4+(before.hash.symbols.length-h.first.toNat)*4

/-- Source mapping resources at precisely the header and complete payload queries used by
    the actual hash readers. The byte ranges are independently retained observations. -/
structure HashResources
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Prop where
  spans : ∃ hashes, hashSpans source before = .ok hashes ∧
    ∀ offset width, (offset,width) ∈ hashes → ClearFor c ⟨offset,width⟩
  mappings : ∀ tag address width offset,
    ((tag = 4 ∧ SysVQuery source before width) ∨ (tag = 0x6ffffef5 ∧ GNUQuery source before width)) →
    selector before.image.dynamic.rows tag = .ok (some address) →
    mapped (segments before.image.programs) address width = .ok offset →
    sourceOffsets before.image.programs rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) address width = [offset]

/-- This sufficient profile protects every symbol role, including symbols outside the
    GNU hashed suffix. It does not identify symbols by their names. -/
def HashRoleStable (before : DirectBoundary.Boundary source) : Prop :=
  ∀ symbol ∈ before.hash.symbols,
    GNURoleQuery.sectionIndex before.image.order symbol ≠ before.image.layout.binding.index ∧
    GNURoleQuery.sectionIndex before.image.order symbol ≠
      SectionVersions.field before.image.layout.sectionRow .link
end ElfDenotation.TypedGapInsertion
