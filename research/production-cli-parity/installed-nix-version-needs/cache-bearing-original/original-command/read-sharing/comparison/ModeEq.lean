import SourceModePair
import ModePairAt
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheRoleMode
theorem modePair_eq (q : FullOutput src text pe dest #[file]) (ok : Licensed src (q.a.f.plan.words++q.b.x.val) [])
    (read : ResolutionCache.Projection.table src (q.a.f.plan.words++q.b.x.val)=.ok v) :
    sourceModePairAt q ok v read = sourceModePair q ok := by
  unfold sourceModePairAt sourceModePair
  by_cases h : v=q.b.v
  · simp only [demand,read,h,↓reduceDIte,bind,Except.bind]
  · simp only [demand,read,Except.ok.injEq,h,↓reduceDIte,bind,Except.bind]
end CacheRoleMode
