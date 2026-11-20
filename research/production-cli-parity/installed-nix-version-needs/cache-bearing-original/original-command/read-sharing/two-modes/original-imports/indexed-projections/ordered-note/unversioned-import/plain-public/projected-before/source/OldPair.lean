import OldBefore
import SelectSchedules
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases CacheFitImage.TwoMode CacheRoleMode
namespace BeforeComparison
def oldSourceModePairAt (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (_v : View)
    (_geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok _v) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.words++xs
  let ⟨p,t,h⟩ ← selectSchedulesMode force src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    (by simpa only [emit_join] using q.noteWords.values.1)
  let orig ← oldSourceBefore q.b p h.down.1
  return ⟨orig.val,t,⟨orig.property.1,h.down.2.1,h.down.2.2.1.trans
    (congrArg (fun m => setMeaning m text force) orig.property.2.1.symm),h.down.2.2.2.trans orig.property.2.2.symm⟩⟩
end BeforeComparison
