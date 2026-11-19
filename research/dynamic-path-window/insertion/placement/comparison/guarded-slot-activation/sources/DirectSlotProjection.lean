import DirectSlotEffect
import PathOrderProjection
namespace ElfDenotation.DirectSlot
open Growth LocalRoles RoleCore RequestedEffects DirectSpecification PathOrderProjection
/-- Use the public Some interpretation on the same path and nonpath subsequences. -/
theorem projected (source : DirectBoundary.readBoundary src=.ok before) (mode : PathMode)
    (g : Available before text first next got) :
    ∃ dst entries, candidate src mode text=.ok dst ∧ runtimeEntries dst=.ok entries ∧
      observe entries=observe (pathMeaning (some (mode,text)) (entriesMeaning before.image)) := by
  obtain ⟨dst,built,read,_,_⟩ := realizes source mode g
  refine ⟨dst,_,built,read,?_⟩
  have absent : ∀ e ∈ entriesMeaning before.image, isPath e=false := by
    intro e member
    obtain ⟨old,inside,rfl⟩ := List.mem_map.mp member
    have rows := (entries_sound (NeededSourceFacts.source_entries before)).1
    have hit : old.row ∈ before.image.dynamic.rows := rows ▸ List.mem_map_of_mem inside
    have nonpath := g.pathless old.row hit
    simp [PathOrderProjection.isPath,entryMeaning,nonpath.1,nonpath.2]
  simpa only [List.append_nil,pathEntry] using
    (restore_position mode text (entriesMeaning before.image) [] (by simpa using absent)).symm
end ElfDenotation.DirectSlot
