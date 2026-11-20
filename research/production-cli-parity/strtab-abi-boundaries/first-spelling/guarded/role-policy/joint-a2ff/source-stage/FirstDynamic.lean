import Patchelf.Elf.Ops.ReplacePath
import Patchelf.Elf.Adapter
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FirstStage

/-- Rows passed through unchanged by both existing dynamic interpreters.
    This describes this typed adapter's behavior, independently of whether
    the first-path reader admits a given numeric tag as harmless. -/
def passive (tag : DynTag) : Bool := match tag with
  | .null | .needed | .rpath | .runpath | .soname | .flags1 | .debug => false
  | _ => true

private theorem step (d : DynEntry) (raw : passive d.tag) (typed : DynamicSection ds) (state : PatchState ds) :
    patchStep typed state d = {state with result := state.result.push d} ∧
    DynamicSection.stepEntry ds typed d = .ok typed := by
  cases h : d.tag <;> simp [passive,h] at raw <;> simp [patchStep,DynamicSection.stepEntry,h]

private theorem foldPassive (xs : List DynEntry) (ok : ∀ d ∈ xs, passive d.tag)
    (typed : DynamicSection ds) (state : PatchState ds) :
    xs.foldl (patchStep typed) state = {state with result := state.result ++ xs.toArray} ∧
    xs.foldlM (DynamicSection.stepEntry ds) typed = .ok typed := by
  induction xs generalizing state with
  | nil => simp [pure,Except.pure]
  | cons d tail ih =>
    have stay := step d (ok d (by simp)) typed state
    have keep := fun x (h : x ∈ tail) => ok x (by simp [h])
    rw [List.foldl_cons,List.foldlM_cons,stay.1,stay.2]
    obtain ⟨out,_⟩ := ih keep {state with result := state.result.push d}
    rw [out]
    refine ⟨?_,(ih keep state).2⟩
    change {state with result := state.result.push d ++ tail.toArray} = _
    have same : state.result.push d ++ tail.toArray = state.result ++ (d::tail).toArray := by
      apply Array.toList_inj.mp; simp
    rw [same]

theorem parses_pathless (ds : StringSection) (xs : List DynEntry)
    (ok : ∀ d ∈ xs, passive d.tag) (z : UInt64) :
    DynamicSection.parseFrom ds (xs.toArray.push ⟨.null,z⟩) = .ok (DynamicSection.empty ds) := by
  rw [DynamicSection.parseFrom,Array.foldlM_push,←Array.foldlM_toList]
  rw [(foldPassive xs ok (DynamicSection.empty ds) (patchInit ds)).2]
  rfl

theorem first_rows (ds : StringSection) (xs : List DynEntry) (ok : ∀ d ∈ xs, passive d.tag)
    (z : UInt64) (mode : Bool) (off : Fin ds.size) :
    patchDynamicEntries (xs.toArray.push ⟨.null,z⟩) ((DynamicSection.empty ds).setRpathTag mode off) =
      ((xs.toArray.push ⟨if mode then .rpath else .runpath,off.val.toUInt64⟩).push ⟨.null,z⟩) := by
  let typed := (DynamicSection.empty ds).setRpathTag mode off
  have keep := (foldPassive xs ok typed (patchInit ds)).1
  change patchDynamicEntries _ typed = _
  rw [patchDynamicEntries,Array.foldl_push,←Array.foldl_toList]
  simp only [keep,patchStep]
  cases mode <;> simp [typed,DynamicSection.setRpathTag,DynamicSection.empty,patchInit,appendSurplusNeeded,appendUnless]
end FirstStage
#print axioms FirstStage.parses_pathless
#print axioms FirstStage.first_rows
