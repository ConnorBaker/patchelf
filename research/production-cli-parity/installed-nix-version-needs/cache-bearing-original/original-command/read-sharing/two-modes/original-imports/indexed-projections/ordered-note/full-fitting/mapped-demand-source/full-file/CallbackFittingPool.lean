import CallbackPool
open Patchelf.Elf ClassView StoredNeeded NeededReplacement CacheRoles CacheFitImage.TwoMode ResolutionCache.Phases
namespace FitRights

/-- The fitting acquisition and the role actually returned by the public callback
see the same pool, from numeric source elections and a fitting-body bound.
The two DYNAMIC row sequences, VAs, views and LOAD lists can differ. -/
theorem callbackFitPool {q : FullOutput force src text pe dest #[file]}
    {result : (s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
      pathNameSource (emit src (q.a.f.plan.words++q.b.x.val))=.ok (some t) ∧
      MappedPathSet.normalize t.meaning=MappedPathSet.setMeaning s.meaning text force ∧
      MappedPathSet.policies t=MappedPathSet.policies s)}
    {valid : Licensed src (q.a.f.plan.words++q.b.x.val) []} {v : View}
    {geo : ResolutionCache.Projection.table src (q.a.f.plan.words++q.b.x.val)=.ok v}
    (h : sourceModePairAt (force:=force) (src:=src) (text:=text) q valid v geo=.ok result)
    (hw : w ∈ result.2.1.worlds) (hr : t ∈ w.2)
    (small : RuntimeRead (emit (FileTrailer.split src pe.elf).body q.a.a.x.val) q.a.f.plan.words sv ls i)
    (sa : poolTag small.rows 5=.ok addr) (sn : poolTag small.rows 10=.ok n)
    (la : poolTag t.rows 5=.ok next) (ln : poolTag t.rows 10=.ok n)
    (first : pageOrigin ls ⟨addr,n⟩=some pos) (last : pageOrigin t.layers ⟨next,n⟩=some pos)
    (bound : pos+n ≤ (FileTrailer.split src pe.elf).body.size) : t.pool=small.pool := by
  obtain ⟨a,k,area,ta,tn,orign,room,model⟩ := callbackPools h w hw t hr
  have ha : a=next := Except.ok.inj (ta.symm.trans la)
  have hk : k=n := Except.ok.inj (tn.symm.trans ln)
  subst a k
  have fullBound := Nat.le_trans bound (CacheFitImage.splitBodyBytes src pe.elf).1
  have same : area = ⟨pos,n⟩ := by
    simpa [View.runtimeOrigin,last,need,fullBound,bind,Except.bind,pure,Except.pure,eq_comm] using orign
  subst area
  rw [model,←poolCells_emitted valid room]
  let fit := emit (emit (FileTrailer.split src pe.elf).body q.a.a.x.val) q.a.f.plan.words
  have sz : pos+n≤fit.size := by simpa [fit] using bound
  have eq := q.fittedPrefix.slice sz
  have read := small.poolRead
  simp only [poolTag] at sa sn
  simp only [View.mappedPool,sa,sn,View.runtimeBytes,View.runtimeOrigin,first,need,show pos+n≤(emit
    (emit (FileTrailer.split src pe.elf).body q.a.a.x.val) q.a.f.plan.words).size from sz,
    decide_true,ite_true,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at read
  exact eq.trans read.2

end FitRights
#print axioms FitRights.callbackFitPool
