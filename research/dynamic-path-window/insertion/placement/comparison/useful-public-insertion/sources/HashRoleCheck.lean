import NamedHashResources
namespace ElfDenotation.TypedGapInsertion
open Growth

def hashRoleCheck (before : DirectBoundary.Boundary source) : Bool :=
  before.hash.symbols.all fun symbol =>
    GNURoleQuery.sectionIndex before.image.order symbol != before.image.layout.binding.index &&
    GNURoleQuery.sectionIndex before.image.order symbol != SectionVersions.field before.image.layout.sectionRow .link

theorem hashRoleCheck_iff (before : DirectBoundary.Boundary source) :
    hashRoleCheck before = true ↔ HashRoleStable before := by
  simp only [hashRoleCheck,HashRoleStable,List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
end ElfDenotation.TypedGapInsertion
