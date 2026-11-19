import OwnerCatalogue
namespace ElfDenotation.AssociatedDynamic
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open NameOnly.RuntimeCore
/-- The actual typed DYNAMIC occurrence and its numeric linked STRTAB. -/
def resolve (source : Buffer) (sections : List SectionVersions.Section) :
    Except String (SectionVersions.Editor.Selection × SectionVersions.Editor.Selection) := do
  let [(dynamicSection,index)] := sections.zipIdx.filter (fun item => SectionVersions.field item.1 .kind == 6)
    | throw "section DYNAMIC policy requires one SHT_DYNAMIC"
  let poolIndex := SectionVersions.field dynamicSection .link
  let linked ← OwnerCatalogue.linkedRow sections dynamicSection
  SectionVersions.checkPool source linked
  let poolOffset := SectionVersions.field linked .offset
  require (source.byte poolOffset == 0) "linked STRTAB lacks initial NUL"
  let offset := SectionVersions.field dynamicSection .offset
  let size := SectionVersions.field dynamicSection .fileSize
  require (0 < size && offset+size ≤ source.size && offset+size ≤ 2^64 &&
    size%16 == 0 && SectionVersions.field dynamicSection .entrySize == 16)
    "section DYNAMIC requires a positive bounded canonical row span"
  return (⟨index,dynamicSection⟩,⟨poolIndex,linked⟩)
end ElfDenotation.AssociatedDynamic
