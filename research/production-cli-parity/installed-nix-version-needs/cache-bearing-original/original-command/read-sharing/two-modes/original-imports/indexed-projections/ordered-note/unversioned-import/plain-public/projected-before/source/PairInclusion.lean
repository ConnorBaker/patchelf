import BeforeInclusion
import OldPair
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases CacheFitImage.TwoMode CacheRoleMode
namespace BeforeComparison
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] selectSchedulesMode oldSourceBefore CacheFitImage.TwoMode.sourceBefore
 theorem pair_included (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (v : View)
    (geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok v)
    (r) (run : oldSourceModePairAt q licensed v geometry = .ok r) :
    sourceModePairAt q licensed v geometry = .ok r := by
  unfold oldSourceModePairAt at run
  obtain ⟨⟨p,t,h⟩,selected,run⟩ := bind_success run
  obtain ⟨original,before,run⟩ := bind_success run
  have newer := old_included q.b p h.down.1 original before
  unfold sourceModePairAt
  dsimp only
  rw [selected]
  dsimp only [bind,Except.bind]
  rw [newer]
  exact run
end BeforeComparison
#print axioms BeforeComparison.pair_included
