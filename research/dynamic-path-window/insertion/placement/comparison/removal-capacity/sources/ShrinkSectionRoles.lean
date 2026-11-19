import ShrinkSectionFrame
import ShrinkTables
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SectionVersions NameOnly.RuntimeCore SharedDocument

theorem section_update {rs : List Section} (idx n : Nat) (known : rs[idx]? = some dyn)
    (kind : field dyn .kind = 6) :
    RootSections rs (updateOne rs idx (resizeSection · n)) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [updateOne],?_⟩
  intro i h k
  simp only [List.get_eq_getElem,updateOne,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  by_cases hit : i=idx
  · subst i
    obtain ⟨_,same⟩ := List.getElem?_eq_some_iff.mp known
    simp only [↓reduceIte]
    exact Or.inr ⟨same ▸ kind, same ▸ kind⟩
  · simp [hit]
end ElfDenotation.SameRootShrink
