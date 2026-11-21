import CacheModeQualified
import CrossCompatible
open Patchelf Patchelf.Elf ClassView StoredNeeded MappedPathSet ResolutionCache.Phases CacheRoles
open Patchelf.Research.Soname
namespace CacheFitImage.TwoMode.PresentRoles

private theorem marked_value {x : Except String α} (h : x=.ok v) : marked x = .ok ⟨v,h⟩ := by cases h; rfl

attribute [local irreducible] CacheRoleMode.selectSchedulesMode emit needRows

theorem before_from_pair (a : Ready src e) (c : SourcePair a)
    (keys : needRows c.before = needRows c.after) :
    sourceBefore a c.after c.newRead = .ok ⟨c.before,c.oldRead,c.meaning,c.policies⟩ := by
  simp [sourceBefore,marked_value c.oldRead,bind,Except.bind,pure,Except.pure,demand,c.meaning,c.policies,keys]

def fromIndependentPair (q : FullOutput force src text pe dest #[file]) (c : SourcePair q.b)
    (valid : Licensed src (q.a.f.words ++ q.b.x.val) []) (v : View)
    (table : ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val) = .ok v) :
    Except String {roles // sourceModePairAt q valid v table = .ok roles} := do
  let ws := q.a.f.words ++ q.b.x.val
  have root : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let ⟨⟨mid,fin,h⟩,fit⟩ ← marked (CacheRoleMode.selectSchedulesMode force src text q.b.x.val ws q.b.v q.b.valid valid q.b.realize.2.1 root)
  let ⟨n⟩ ← demand (needRows c.before = needRows c.after) "cache erase changed version selectors"
  have same : mid=c.after := Option.some.inj (Except.ok.inj (h.down.1.symm.trans c.newRead))
  have actual := before_from_pair q.b c n
  return ⟨⟨c.before,fin,⟨c.oldRead,h.down.2.1,(same ▸ h.down.2.2.1 : normalize fin.meaning = setMeaning c.after.meaning text force).trans
    (congrArg (fun m => setMeaning m text force) c.meaning.symm),(same ▸ h.down.2.2.2 : policies fin=policies c.after).trans c.policies.symm⟩⟩,by
    subst mid
    obtain ⟨old,last,meaning,policy⟩ := h
    dsimp only [ws] at fit
    simp only [sourceModePairAt,fit,actual,bind,Except.bind,pure,Except.pure]⟩
def derive (q : FullOutput force src text pe dest #[file]) (valid : Licensed src (q.a.f.words++q.b.x.val) [])
    (table : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok q.b.v) :=
  crossSourceFixed q.b >>= fun c => fromIndependentPair q c valid q.b.v table
end CacheFitImage.TwoMode.PresentRoles
