import RehomeSequenceAdmission
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings NameOnly.RuntimeCore
open TypedGapInsertion GapInsertion UsefulConstruction
set_option linter.concreteInstances false
variable [QueryPolicy]

/-- Every old admitted rehome with the earlier ordinary path/symbol removal
resources qualifies its actual middle. It needs no future relocation footprint. -/
theorem compose_original_resources
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (geometry : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (symbols : RehomeReferences.SymbolClear before (versionLocations (sourcePlacement_iff.mp h)).1
      (versionLocations (sourcePlacement_iff.mp h)).2 (requestedDynamicSize before .runpath text-16) = true)
    (roles : RuntimeRoles.discover src before.image.order before.image.programs before.image.dynamic.rows = .ok (m,p))
    (ent : selector before.image.dynamic.rows 11 = .ok (some 24))
    (table : selector before.image.dynamic.rows 6 = .ok (some address))
    (main : ∀ r, m=some r → rangeReady (sourcePlacement_iff.mp h) r)
    (plt : ∀ r, p=some r → rangeReady (sourcePlacement_iff.mp h) r)
    (query : ∀ rows ∈ [optionRows m,optionRows p], ∀ n ∈ ordinals rows, demandReady (sourcePlacement_iff.mp h) address n)
    (detected : qualifyRehome true src text = .ok proof) : RehomeAndRemove src text := by
  refine ⟨proof,detected,rehome_remove_admission h u geometry symbols roles ent table ?_ detected⟩
  intro group mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact budget_from_source _ main (query _ List.mem_cons_self)
  · exact budget_from_source _ plt (query _ (by simp))
end ElfDenotation.RelocationNames
