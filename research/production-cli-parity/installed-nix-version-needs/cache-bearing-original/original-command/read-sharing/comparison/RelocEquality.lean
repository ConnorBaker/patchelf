import OldReloc
open Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases.Relocations
theorem observed_eq_original (src ws a b orig fresh valid) :
    observed src ws a b orig fresh valid = observedOriginal src ws a b orig fresh valid := by
  unfold observed observedPair observedOriginal
  change (Functor.map (f := Except String) _ _) = _
  simp only [map_bind]
  apply bind_congr
  intro _
  cases h : (a.dynamicExtents src a.pht.pos)[0]? with
  | none => rfl
  | some e => simp only [map_bind, map_pure]
end Patchelf.Elf.ResolutionCache.Phases.Relocations
