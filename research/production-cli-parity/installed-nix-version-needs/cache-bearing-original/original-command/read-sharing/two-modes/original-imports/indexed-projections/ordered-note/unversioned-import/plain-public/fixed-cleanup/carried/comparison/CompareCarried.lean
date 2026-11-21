import CacheModePair
import CacheModeQualified
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheFitImage.TwoMode
def beforeAgain (_a : Ready src e) (p : PathNameSource)
    (_fresh : pathNameSource (emit src _a.x.val) = .ok (some p)) :
    Except String {s // pathNameSource src = .ok (some s) ∧ s.meaning = p.meaning ∧ policies s = policies p} := do
  let ⟨some s,read⟩ ← marked (pathNameSource src) | throw "missing original path roles"
  let ⟨kept⟩ ← demand ((s.meaning == p.meaning) = true ∧ policies s = policies p ∧
    needRows s = needRows p) "cache erase changed retained meaning or version selectors"
  return ⟨s,read,beq_iff_eq.mp kept.1,kept.2.1⟩


attribute [local irreducible] pathNameSource policies PathNameSource.meaning
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
private theorem mark_eq {r : Except String α} (h : r = .ok x) : marked r = .ok ⟨x,h⟩ := by cases h; rfl
theorem before_selected (original : {s : PathNameSource // pathNameSource src = .ok (some s)})
    (a : Ready src e) (p : PathNameSource) (opened : pathNameSource (emit src a.x.val) = .ok (some p)) :
    sourceBefore original p = beforeAgain a p opened := by
  obtain ⟨s,read⟩ := original
  unfold beforeAgain
  rw [mark_eq read]
  rfl
open CacheRoleMode
def pairAgain (q : FullOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (_v : View)
    (_geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok _v) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.words++xs
  let ⟨p,t,h⟩ ← selectSchedulesMode force src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    (by simpa only [emit_join] using q.noteWords.values.1)
  let orig ← beforeAgain q.b p h.down.1
  return ⟨orig.val,t,⟨orig.property.1,h.down.2.1,h.down.2.2.1.trans
    (congrArg (fun m => setMeaning m text force) orig.property.2.1.symm),h.down.2.2.2.trans orig.property.2.2.symm⟩⟩
attribute [local irreducible] selectSchedulesMode sourceBefore beforeAgain
theorem pair_eq {force src text pe dest file} (q : FullOutput force src text pe dest #[file]) valid v geo :
    sourceModePairAt q valid v geo = pairAgain q valid v geo := by
  unfold sourceModePairAt pairAgain
  apply congrArg
  funext r
  rcases r with ⟨p,t,h⟩
  dsimp only
  rw [before_selected q.originalRoles q.b p h.down.1]
def reReadSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  withPair force (actualPhase force) src text dest file (fun q valid v geo => pairAgain q valid v geo)
theorem same_set (force : Bool) (src : ByteArray) (text dest file : String) :
    originalSet force src text dest file = reReadSet force src text dest file := by
  unfold originalSet qualifyCommand reReadSet
  congr 1
  funext pe q valid v geo
  exact pair_eq q valid v geo
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.pair_eq

#print axioms CacheFitImage.TwoMode.same_set
