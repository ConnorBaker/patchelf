import RuntimeOldAgreement
import StrippedRuntimeRemoval
namespace ElfDenotation.RuntimeTrailingRemoval
open Growth LocalRoles RoleCore DirectSpecification

/-- Additional actual GOT observation on the OLD Boundary-admitted domain only.
The low section-free useful domain is not given a GOT guarantee by this corollary. -/
theorem runtime_got_useful_old_domain
    (sourceRead : DirectBoundary.readBoundary source = .ok before)
    (g : StrippedRemoval.Resources before kept last)
    (selected : NameOnly.RuntimeCore.selector before.image.dynamic.rows 3 = .ok got)
    (resources : StrippedRemoval.OptionalGOTResources before kept.length got) :
    ∃ old target a b,
      (runtime source).map (fun doc => doc.entries.map entryMeaning) = .ok old ∧
      remove source = .ok target ∧ target.size=source.size ∧
      (runtime target).map (fun doc => doc.entries.map entryMeaning) = .ok (pathMeaning none old) ∧
      RuntimeGOT.observe source = .ok a ∧ RuntimeGOT.observe target = .ok b ∧ a.got=b.got := by
  obtain ⟨old,target,a,b,oldRead,built,sz,newRead,oldGOT,newGOT,same⟩ :=
    StrippedRemoval.remove_runtime_useful sourceRead g selected resources
  refine ⟨old,target,a,b,?_,(remove_eq_old sourceRead g).trans built,sz,?_,oldGOT,newGOT,same⟩
  · exact oldRead
  · exact newRead
end ElfDenotation.RuntimeTrailingRemoval
