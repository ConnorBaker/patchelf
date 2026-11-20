import LinkedNamesHeld
import ScheduleRights
import FullFittingSections
open Patchelf.Elf ClassView StoredNeeded MappedPathSet MappedRequirements CacheFitImage
namespace FitRights

/-- Successful version-resource acquisition walked every role in each selected world. -/
theorem role_entries {src : ByteArray} (success : versionResources src s = .ok resources)
    (world : (page,roles) ∈ s.worlds) (member : r ∈ roles) :
    ∃ es, demandRows s.view src r.layers r.rows r.pool = .ok es := by
  rw [versionSteps] at success
  obtain ⟨_,_,walk⟩ := stepOk success
  let P := ∃ es, demandRows s.view src r.layers r.rows r.pool = .ok es
  change P
  apply loop _ _ _ (fun _ => P) (fun w => r ∈ w.2) _ (.inr ⟨_,world,member⟩) walk
  intro w hw acc z step
  unfold stepWorld at step
  obtain ⟨out,inner,ret⟩ := stepOk step
  cases ret
  refine ⟨_,rfl,?_⟩
  rintro (prior|picked)
  · exact prior
  · apply loop _ _ _ (fun _ => P) (fun x => x = r) _ (.inr ⟨r,picked,rfl⟩) inner
    intro role hm a z step
    obtain ⟨out,rfl,_⟩ := keepStep (r:=⟨0,0⟩) step
    refine ⟨out,rfl,?_⟩
    rintro (prior|rfl)
    · exact prior
    · have first := step
      unfold rawStep versionStep at first
      obtain ⟨entries,read,_⟩ := stepOk first
      exact ⟨entries,read⟩

theorem fitting_entries (q : TwoMode.FullOutput force src text pe dest files) :
    let small := emit (FileTrailer.split src pe.elf).body q.a.a.x.val
    ∃ s, pathNameSource small = .ok (some s) ∧
      ∀ world ∈ s.worlds, ∀ r ∈ world.2, ∃ es,
        demandRows s.view small r.layers r.rows r.pool = .ok es := by
  obtain ⟨s,rs,chosen,success,_⟩ := schedule_reads q.a.f.plan
  exact ⟨s,chosen,fun ⟨_,_⟩ hw _ hr => role_entries success hw hr⟩
end FitRights
