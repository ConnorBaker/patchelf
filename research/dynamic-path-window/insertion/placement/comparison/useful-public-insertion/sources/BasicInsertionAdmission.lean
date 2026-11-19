import NamedDocumentImage
import NamedSymbolResources
import HashResourceCheck
import NamedOwnerAlignment
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion NamedSectionTable

def symbolResourceCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  clearHashCheck c before.symbols.offset (before.symbols.count*24) &&
    match selector before.image.dynamic.rows 6 with
    | .ok (some address) => sourceOffsets before.image.programs rw rx wi ri
        (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path)
        address (before.symbols.count*24) == [before.symbols.offset]
    | _ => true

theorem symbolResourceCheck_sound
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (checked : symbolResourceCheck c = true) : SymbolResources c := by
  simp only [symbolResourceCheck,Bool.and_eq_true] at checked
  refine ⟨clearHashCheck_sound c checked.1,?_⟩
  intro address selected
  simpa only [selected,beq_iff_eq] using checked.2

def documentResourceCheck
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  FullTableSourceGeometry.geometry? true source before mode path rx rw relro ri wi li di sym got ss ps &&
  decide (rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) &&
  (before.image.retained.all fun r => sourceOffsets before.image.programs rw rx wi ri
    (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path)
    r.address r.size == [r.offset]) &&
  decide (source.size ≤ 2^64) && UsefulSuccess.noSectionOverlap before.image &&
  admits before ((sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
    (dynamicIndex before) (poolIndex before) (versionLocations c).1 (versionLocations c).2

theorem documentResourceCheck_sound
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (need : VersionSourceProfile c OwnerCatalogue.need before.image.versionSelection)
    (checked : documentResourceCheck c = true) : DocumentResources c := by
  simp only [documentResourceCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨geometry,noWrap⟩,opaqueEq⟩,word⟩,separate⟩,table⟩ := checked
  exact ⟨geometry,noWrap,opaqueEq,word,separate,table,need⟩

def addressAlignedCheck (rows : List SectionVersions.Section) (index address : Nat) : Bool :=
  rows[index]?.all fun r => (SectionVersions.field r .kind == 0 || SectionVersions.field r .alignment == 0) ||
    address % SectionVersions.field r .alignment == 0

theorem addressAlignedCheck_sound
    (checked : addressAlignedCheck rows index address = true) : addressAligned rows index address := by
  intro r selected kind alignment
  rw [addressAlignedCheck,selected] at checked
  change ((SectionVersions.field r .kind == 0 || SectionVersions.field r .alignment == 0) ||
    address % SectionVersions.field r .alignment == 0) = true at checked
  simp only [Bool.or_eq_true,beq_iff_eq] at checked
  rcases checked with (h|h)|h
  · exact (kind h).elim
  · exact (alignment h).elim
  · exact h
end ElfDenotation.TypedGapInsertion
