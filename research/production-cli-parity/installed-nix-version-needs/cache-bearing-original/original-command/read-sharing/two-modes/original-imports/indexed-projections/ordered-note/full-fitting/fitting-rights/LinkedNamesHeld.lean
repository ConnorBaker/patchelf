import LoopRights
import VersionFrames
open Patchelf.Elf ClassView StoredNeeded MappedPathSet CacheFitImage
namespace FitRights
macro "scan_reads" h:ident st:ident item:ident : tactic => `(tactic| (
    obtain ⟨result,scan,ret⟩ := stepOk $h
    cases ret; refine ⟨_,rfl,fun old => ?_⟩
    apply keep _ _ _ (fun rs => $item ∈ rs) _ ($st old) scan
    intro s hm a z h
    obtain ⟨rs,walk,ret⟩ := stepOk h
    cases ret; refine ⟨_,rfl,fun held => ?_⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at walk
    apply keep _ _ _ (fun rs => $item ∈ rs) _ held walk
    intro i hi a z h
    obtain ⟨off,_,h⟩ := stepOk h
    cases off <;> cases h <;> exact ⟨_,rfl,by simp_all⟩))
private theorem keepStep {entries : PathNameRole → Except String (List MappedRequirements.DemandEntry)} {size : Nat} {role : PathNameRole} (hit : versionStep size origin available entries role xs = .ok z) :
    ∃ ys, z = .yield ys ∧ (r ∈ xs → r ∈ ys) := by
  unfold versionStep at hit
  obtain ⟨es,_,rest⟩ := stepOk hit
  dsimp only at rest
  split at rest
  next =>
    obtain ⟨_,_,rest⟩ := stepOk rest
    obtain ⟨_,_,rest⟩ := stepOk rest
    obtain ⟨⟨reads,spans⟩,initial,rest⟩ := stepOk rest
    have start : r ∈ xs → r ∈ reads := by
      intro old
      apply keep _ _ _ (fun p => r ∈ p.fst) _ old initial
      intro e hm a z h
      cases h; exact ⟨_,rfl,List.mem_append_right _⟩
    dsimp only [bind,Except.bind,pure,Except.pure] at rest
    split at rest
    · obtain ⟨_,_,rest⟩ := stepOk rest
      obtain ⟨_,_,rest⟩ := stepOk rest
      scan_reads rest start r
    · scan_reads rest start r
  next =>
    have start : r ∈ xs → r ∈ xs := id
    dsimp only [bind,Except.bind,pure,Except.pure] at rest
    split at rest
    · obtain ⟨_,_,rest⟩ := stepOk rest
      obtain ⟨_,_,rest⟩ := stepOk rest
      scan_reads rest start r
    · cases rest; exact ⟨_,rfl,id⟩
theorem linked_names (run : versionResources src s = .ok resources) :
    ∃ initial, PathVersionNeeds.sectionsWith versionNameSpans src s.view = .ok initial ∧
      ∀ r ∈ initial.flatten.flatten, r ∈ resources := by
  rw [versionSteps] at run
  obtain ⟨initial,read,walk⟩ := stepOk run
  refine ⟨initial,read,fun r old => ?_⟩
  apply keep _ _ _ (fun rs => r ∈ rs) _ old walk
  intro world hm a z h
  unfold stepWorld at h
  obtain ⟨rs,inner,ret⟩ := stepOk h
  cases ret; refine ⟨_,rfl,fun held => ?_⟩
  apply keep _ _ _ (fun l => r ∈ l) _ held inner
  intro role hm a z h
  exact keepStep h
end FitRights
