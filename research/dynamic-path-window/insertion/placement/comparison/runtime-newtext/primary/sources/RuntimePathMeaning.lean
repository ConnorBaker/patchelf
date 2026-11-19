import RuntimeRemovalProof
import PathDeletionMeaning
namespace ElfDenotation.RuntimeTrailingRemoval
open Growth LocalRoles RoleCore DirectSpecification RequestedEffects


def meaning (source : Buffer) : Except String (List EntryMeaning) :=
  (runtime source).map fun payload => payload.entries.map entryMeaning

theorem meaning_useful (head : NameOnly.RuntimeCore.runtimeHeader source = .ok (order,h))
    (ps : NameOnly.RuntimeCore.readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p => p.kind.val == 2) = [owner])
    (g : Resources source h owner payload kept last) :
    ∃ old target, meaning source = .ok old ∧ remove source = .ok target ∧
      meaning target = .ok (pathMeaning none old) := by
  obtain ⟨target,built,_,old,new,_⟩ := remove_useful head ps decoded selected g
  refine ⟨payload.entries.map entryMeaning,target,?_,built,?_⟩
  · simp [meaning,old,Except.map]
  · simp only [meaning,new,Except.map,pathMeaning_none,List.filter_map]
    apply congrArg (fun l : List Entry => Except.ok (l.map entryMeaning))
    apply List.filter_congr
    intro e _
    simp [retained,entryMeaning,bne]
end ElfDenotation.RuntimeTrailingRemoval
