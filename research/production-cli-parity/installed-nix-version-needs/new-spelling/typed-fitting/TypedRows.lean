import TypedSlot
import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter
namespace Patchelf.Research.FittingSlot
def recast (st : PatchState ds) (ds' : StringSection) : PatchState ds' :=
  ⟨st.result,st.typedNeededIdx,st.flags1Applied,st.debugApplied,st.rpathApplied,
    st.runpathApplied,st.sonameApplied,st.nullEntry⟩

theorem step_rebase (h : ds.SizeLE ds') (d : DynamicSection ds) (s : PatchState ds) (e : DynEntry) :
    patchStep (d.rebase h) (recast s ds') e = recast (patchStep d s e) ds' := by
  cases e with
  | mk tag value =>
    cases tag <;> try rfl
    case needed =>
      simp only [patchStep,DynamicSection.rebase,recast,Array.size_map]
      split <;> simp_all <;> rfl
    case runpath => cases q : d.runpath <;> simp [patchStep,DynamicSection.rebase,q,recast]
    case rpath => cases q : d.rpath <;> simp [patchStep,DynamicSection.rebase,q,recast]
    case soname => cases q : d.soname <;> simp [patchStep,DynamicSection.rebase,q,recast]
    case flags1 => cases q : d.flags1 <;> simp [patchStep,DynamicSection.rebase,q,recast]
    case debug => cases q : d.debug <;> simp [patchStep,DynamicSection.rebase,q,recast]
theorem surplus_rebase (h : ds.SizeLE ds') (d : DynamicSection ds) (a : Array DynEntry) (n : Nat) :
    appendSurplusNeeded (d.rebase h) a n = appendSurplusNeeded d a n := by
  simp [appendSurplusNeeded,DynamicSection.rebase]
  rfl
theorem rows_rebase (h : ds.SizeLE ds') (d : DynamicSection ds) (a : Array DynEntry) :
    patchDynamicEntries a (d.rebase h) = patchDynamicEntries a d := by
  have loop : a.foldl (patchStep (d.rebase h)) (patchInit ds') =
      recast (a.foldl (patchStep d) (patchInit ds)) ds' := by
    refine Adapter.Array.foldl_rel (fun s t => s = recast t ds') (patchStep (d.rebase h)) (patchStep d) ?_ a (patchInit ds') (patchInit ds) rfl
    intro s t row eq
    rw [eq,step_rebase]
  simp only [patchDynamicEntries, loop, recast, surplus_rebase]
  simp [DynamicSection.rebase, Option.map_map, Function.comp_def]
theorem symbols_rebase (h : ds.SizeLE ds') (s : SymbolSection ds) :
    (s.rebase h).symbols.map symbolOfTyped = s.symbols.map symbolOfTyped := by
  simp [SymbolSection.rebase,Array.map_map,symbolOfTyped,Function.comp_def]
end Patchelf.Research.FittingSlot
