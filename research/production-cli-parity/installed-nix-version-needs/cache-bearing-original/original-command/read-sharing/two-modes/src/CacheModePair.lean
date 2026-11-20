import SelectSchedules
import CrossAcquire
import CacheModeOutput
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheFitImage.TwoMode
open CacheRoleMode
def sourceModePairAt (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.plan.words++q.b.x.val) []) (v : View)
    (geometry : ResolutionCache.Projection.table src (q.a.f.plan.words++q.b.x.val) = .ok v) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.plan.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.plan.words++xs
  let c ← CacheRoles.crossSource q.b
  let ⟨keep⟩ ← demand (v=q.b.v) "fitting changed selected table geometry"
  let ⟨p,t,h⟩ ← selectSchedulesMode force src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    ((ResolutionCache.Projection.view_eq q.b.enough licensed).trans (geometry.trans (congrArg Except.ok keep)))
  return ⟨c.before,t,⟨c.oldRead,h.down.2.1,by
    obtain rfl := Option.some.inj (Except.ok.inj (h.down.1.symm.trans c.newRead))
    exact ⟨h.down.2.2.1.trans (congrArg (fun m => setMeaning m text force) c.meaning.symm),
      h.down.2.2.2.trans c.policies.symm⟩⟩⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.sourceModePairAt
