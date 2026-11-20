import SelectSchedules
import CrossAcquire
import PlannedOutput
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheRoleMode
def sourceModePair (q : FullOutput src text pe dest #[file])
    (licensed : Licensed src (q.a.f.plan.words++q.b.x.val) []) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.plan.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text true ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.plan.words++xs
  let c ← CacheRoles.crossSource q.b
  let ⟨keep⟩ ← demand (ResolutionCache.Projection.table src ys=.ok q.b.v) "fitting changed selected table geometry"
  let ⟨p,t,h⟩ ← selectSchedules src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    ((ResolutionCache.Projection.view_eq q.b.enough licensed).trans keep)
  return ⟨c.before,t,⟨c.oldRead,h.down.2.1,by
    obtain rfl := Option.some.inj (Except.ok.inj (h.down.1.symm.trans c.newRead))
    exact ⟨h.down.2.2.1.trans (congrArg (fun m => setMeaning m text true) c.meaning.symm),
      h.down.2.2.2.trans c.policies.symm⟩⟩⟩
end CacheRoleMode
#print axioms CacheRoleMode.sourceModePair
