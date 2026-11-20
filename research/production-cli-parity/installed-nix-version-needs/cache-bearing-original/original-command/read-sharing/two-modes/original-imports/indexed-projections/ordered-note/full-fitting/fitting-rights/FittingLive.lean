import SourceRoleView
import PlanLiveRoots
import FullFittingSections

open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

/-- Every linked requirement actually elected in the fitting image has its original
successful record walk and retained first-NUL spelling under the fitting writes. -/
theorem FullOutput.liveFitting (q : FullOutput force src text pe dest files) :
    let small := emit (FileTrailer.split src pe.elf).body q.a.a.x.val
    ∀ r ∈ roots q.a.a.v (countAt q.a.a.v small),
      LiveRoot small q.a.f.plan.words q.a.a.v.format r := by
  dsimp only
  obtain ⟨s,_,selected,_,_⟩ := FitRights.schedule_reads q.a.f.plan
  have eq := (FitRights.selectedView selected).symm.trans q.a.a.realize.2.1
  rw [← Except.ok.inj eq]
  exact fun r h => FitRights.planRoot q.a.f.plan selected h

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.FullOutput.liveFitting
