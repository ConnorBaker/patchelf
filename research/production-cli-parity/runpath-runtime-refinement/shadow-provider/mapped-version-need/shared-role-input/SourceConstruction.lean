import Patchelf.Elf.NeededSpelling

namespace Patchelf.Elf
open ClassView StoredNeeded

/-- All premises concern one original role's selected inputs. -/
theorem MappedRequirements.role_from_source
    (dynamic : v.mappedDynamic src layers origin = .ok (dyn, rows))
    (pool : v.mappedPool src layers rows = .ok (base, bytes))
    (strings : refStrings bytes rows = .ok names)
    (needs : MappedRequirements.atRows v src layers rows bytes = .ok reqs)
    (versions : MappedVersym.atRows v src layers dyn rows ⟨bytes⟩ = .ok table) :
    MappedRequirements.readRole v src layers origin =
      .ok ⟨origin,(dyn,rows),(base,bytes),names,reqs,table⟩ := by
  simp [MappedRequirements.readRole,dynamic,pool,strings,needs,versions,Bind.bind,Except.bind,pure,Except.pure]

/-- Both consumers may have the same physical origin. Their observations remain ordered. -/
theorem MappedRequirements.elect_pair
    (parsed : ClassView.view src = .ok v) (profile : v.i386Pages src = some layers)
    (linked : v.dynamicStrings src = .ok names)
    (pht : v.i386ProgramRoles src layers = .ok [a,b])
    (first : readRole v src layers a = .ok ra) (second : readRole v src layers b = .ok rb) :
    elect src = .ok (some ⟨v,layers,names,[ra,rb]⟩) := by
  simp [elect,parsed,profile,linked,pht,List.mapM_cons,first,second,Bind.bind,Except.bind,pure,Except.pure]

open NeededReplacement in
theorem source_useful_non_i386
    (parsed : ClassView.view src = .ok v) (other : v.linuxI386 src = false)
    (cache : (noRuntimeCache src.size).run src = .ok ((),frame)) (ready : Useful src pairs frame) :
    ∃ dst, foreignReplaceWithSpelling src pairs page = .ok dst ∧ Effect src dst pairs := by
  obtain ⟨dst,run,effect,_⟩ := foreignStored_useful cache ready
  have source : MappedRequirements.elect src = .ok none := by
    simp [MappedRequirements.elect,parsed,View.i386Pages,other,guard,Bind.bind,Except.bind,pure,Except.pure]
    rfl
  have keep : retainForeignOperands src dst = .ok () := by
    by_cases same : src == dst <;>
      simp [retainForeignOperands,same,parsed,other,Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨dst,foreignWith_stored source run keep (by rfl),effect⟩

end Patchelf.Elf

#print axioms Patchelf.Elf.MappedRequirements.role_from_source
#print axioms Patchelf.Elf.MappedRequirements.elect_pair
#print axioms Patchelf.Elf.source_useful_non_i386
