import CountedProof
import SelectSchedules
import CrossAcquire
import CacheModeOutput
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheFitImage.TwoMode
open CacheRoleMode
def needRows (s : PathNameSource) :=
  s.worlds.map fun w => (w.1,w.2.map fun (r : PathNameRole) => r.rows.filter (fun row => row.1 == 0x6ffffffe))

def sourceBefore (a : Ready src e) (p : PathNameSource)
    (fresh : pathNameSource (emit src a.x.val) = .ok (some p)) :
    Except String {s // pathNameSource src = .ok (some s) ∧ s.meaning = p.meaning ∧ policies s = policies p} := do
  match CacheRoles.crossSource a with
  | .ok c =>
    return ⟨c.before,by
      obtain rfl := Option.some.inj (Except.ok.inj (fresh.symm.trans c.newRead))
      exact ⟨c.oldRead,c.meaning,c.policies⟩⟩
  | .error why =>
    let ⟨some s,read⟩ ← marked (pathNameSource src) | throw why
    let keys := needRows s
    let ⟨kept⟩ ← demand ((s.meaning == p.meaning) = true ∧ policies s = policies p ∧
      keys = needRows p ∧ keys.all (fun w => w.2.all Array.isEmpty) = true) why
    return ⟨s, read, beq_iff_eq.mp kept.1, kept.2.1⟩

def sourceModePairAt (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (_v : View)
    (_geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok _v) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.words++xs
  let ⟨p,t,h⟩ ← selectSchedulesMode force src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    (by simpa only [emit_join] using q.noteWords.values.1)
  let orig ← sourceBefore q.b p h.down.1
  return ⟨orig.val,t,⟨orig.property.1,h.down.2.1,h.down.2.2.1.trans
    (congrArg (fun m => setMeaning m text force) orig.property.2.1.symm),h.down.2.2.2.trans orig.property.2.2.symm⟩⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.sourceModePairAt
