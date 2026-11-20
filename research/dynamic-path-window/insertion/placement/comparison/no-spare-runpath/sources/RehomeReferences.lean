import RunpathChoice
import UsefulInsertion

namespace ElfDenotation.RehomeReferences
open Growth LocalRoles RoleCore DirectSpecification DirectBoundary CheckedGapInsertion
open TypedGapInsertion GapInsertion

private def textRef (e : EntryMeaning) := e.text.map (e.tag, ·)

private theorem references_read (b : Boundary file) :
    RunpathChoice.references file = .ok ((entries b.image).filterMap textRef) := by
  rw [RunpathChoice.references, runtimeEntries_source b]
  simp only [entries,List.filterMap_map,Except.map]
  congr 2
  funext e
  unfold Function.comp textRef
  by_cases h : (e.tag == 6 || e.tag == 0x6ffffef5) = true <;> simp [h]

private theorem pathless (b : Boundary file)
    (h : b.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true) :
    ∀ e ∈ entries b.image, PathOrderProjection.isPath e = false := by
  intro e he
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
  obtain ⟨raw,rawMem,rfl⟩ := List.mem_map.mp mem
  have rows := (entries_sound (NeededSourceFacts.source_entries b)).1
  have absent := List.all_eq_true.mp h raw.row (rows.symm ▸ List.mem_map_of_mem rawMem)
  simp only [Bool.and_eq_true,bne_iff_ne] at absent
  dsimp only [entryMeaning]
  by_cases k : (raw.row.1.val == 6 || raw.row.1.val == 0x6ffffef5) = true <;>
    simp [k,PathOrderProjection.isPath,absent.1,absent.2]

theorem project (b : Boundary src) (a : Boundary dst)
    (absent : b.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true)
    (effect : Effect b a (some (.runpath,text)) watch) : RunpathChoice.Effect src dst text := by
  let refs := (entries b.image).filterMap textRef
  have old := references_read b
  have new := references_read a
  have noPath := pathless b absent
  rw [effect.ordered,PathOrderProjection.prepend_on_pathless _ _ _ noPath] at new
  have noRefs : refs.filter RunpathChoice.isPath = [] := List.filter_eq_nil_iff.mpr (by
    intro ref hr
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp hr
    cases h : e.text <;> simp [textRef,h] at eq
    subst ref
    simpa [RunpathChoice.isPath,PathOrderProjection.isPath] using noPath e mem)
  change RunpathChoice.references src = .ok refs at old
  change RunpathChoice.references dst = .ok ((29,text)::refs) at new
  refine ⟨refs.filter (fun r => !RunpathChoice.isPath r),?_,?_⟩
  · rw [RunpathChoice.observe,old]
    change Except.ok (_,_) = _
    rw [noRefs]
  · rw [RunpathChoice.observe,new]
    change Except.ok (_,_) = _
    simp only [List.filter_cons,show RunpathChoice.isPath (29,text) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, noRefs]

theorem useful (placement : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp placement) watch) :
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      RunpathChoice.Effect src result.val text := by
  obtain ⟨result,success⟩ := realize_useful placement watch u
  obtain ⟨b,a,w,read,_,_,eff⟩ := result.property
  have eq := before.readback.symm.trans read
  cases Except.ok.inj eq
  exact ⟨result,success,project before a (sourcePlacement_iff.mp placement).absent eff⟩
/-- This is conditional on both steps succeeding under one watch. -/
theorem roundtrip_observed (run : TypedGapInsertion.roundTrip src mode text = .ok result) :
    RunpathChoice.observe result.val = RunpathChoice.observe src := by
  cases eq : TypedGapInsertion.roundTrip src mode text with
  | error e => simp [eq] at run
  | ok r =>
    cases Except.ok.inj (eq.symm.trans run)
    obtain ⟨b,mid,m,a,w,_,_,_,_,_,_,ordered⟩ := result.property
    rw [RunpathChoice.observe,RunpathChoice.observe,references_read a,references_read b,ordered]
end ElfDenotation.RehomeReferences
