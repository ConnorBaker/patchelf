import AssignRights
import PreparedRights
import OldSource
open Patchelf.Elf ClassView StoredNeeded MappedPathSet OriginalComparison
namespace FitRights
theorem material_reads {tables : List (PathNameRole × Span)} (mat : materials src = .ok (s,tables,frames)) :
    ∃ p rs, pathNameSource src = .ok (some s) ∧ prepare src s 29 false = .ok p ∧
      versionResources src s = .ok rs ∧ frames = p.reads ++ rs := by
  unfold materials at mat
  obtain ⟨selected,root,rest⟩ := stepOk mat
  cases selected with
  | none => change Except.error _ = Except.ok _ at rest; cases rest
  | some source =>
    obtain ⟨rs,vr,rest⟩ := stepOk rest
    obtain ⟨p,hp,rest⟩ := stepOk rest
    obtain ⟨tabs,_,ret⟩ := stepOk rest
    cases ret
    exact ⟨p,rs,root,hp,vr,rfl⟩

theorem schedule_reads (plan : OriginalComparison.Source opts src text e) :
    ∃ s rs, pathNameSource src = .ok (some s) ∧ versionResources src s = .ok rs ∧
      ∀ r : Span, r.pos+r.len ≤ src.size →
        (r ∈ rs ∨ ∃ sec ∈ s.view.sections, sec.kind = 0x6ffffffe ∧ sec.file = r) →
        Licensed src plan.words [r] := by
  have schedule := plan.schedule
  unfold oldPlan at schedule
  obtain ⟨⟨s,tabs,frames⟩,mat,hit⟩ := stepOk schedule
  obtain ⟨p,rs,root,hp,vr,rfl⟩ := material_reads mat
  refine ⟨s,rs,root,vr,fun r bound enrolled => assigned hit plan.license ?_ bound⟩
  apply List.mem_append_right
  rcases enrolled with h | ⟨sec,mem,kind,rfl⟩
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (prepared hp sec mem kind)
end FitRights
