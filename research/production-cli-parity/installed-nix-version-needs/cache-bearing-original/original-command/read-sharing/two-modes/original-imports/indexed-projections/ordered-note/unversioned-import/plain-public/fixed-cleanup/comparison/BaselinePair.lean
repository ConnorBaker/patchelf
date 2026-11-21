import OldPair
import CacheModePair
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases CacheFitImage.TwoMode CacheRoleMode
example (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (v : View)
    (geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok v) :
    BeforeComparison.oldSourceModePairAt q licensed v geometry =
      sourceModePairAt q licensed v geometry := rfl
