import ActualSelectorPair
import ElectedPoolPrefix
import ProjectedSpellingPool
open Patchelf.Elf ClassView StoredNeeded MappedRequirements CacheRoles CacheRoleMode NeededReplacement
open Patchelf.Research ResolutionCache.Phases CacheFitImage.TwoMode
namespace FitRights

/-- The concrete pool origin is data of the callback, exposed as a source projection. -/
def PoolElection (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) : Prop :=
  ∃ addr n area, poolTag r.rows 5 = .ok addr ∧ poolTag r.rows 10 = .ok n ∧
    v.runtimeOrigin (some r.layers) src addr n = .ok area ∧
    area.pos+area.len ≤ src.size ∧ r.pool = poolCells src ws area

private theorem sourcePool {p : RuntimeRead src ws v layers origin}
    (built : runtimeRead src ws valid v layers origin n = .ok p) :
    ∃ addr size area, poolTag p.rows 5 = .ok addr ∧ poolTag p.rows 10 = .ok size ∧
      v.runtimeOrigin (some layers) src addr size = .ok area ∧ area.pos+area.len ≤ src.size ∧
        p.pool = poolCells src ws area := by
  unfold runtimeRead at built
  dsimp only at built
  split at built
  next =>
    iterate 3 obtain ⟨_,_,built⟩ := bind_ok built
    obtain ⟨⟨addr,ha⟩,_,built⟩ := bind_ok built
    obtain ⟨⟨size,hs⟩,_,built⟩ := bind_ok built
    obtain ⟨⟨area,hp⟩,_,built⟩ := bind_ok built
    obtain ⟨⟨pool,eq⟩,got,built⟩ := bind_ok built
    obtain ⟨_,_,ret⟩ := bind_ok built
    cases ret
    have bound : area.pos+area.len ≤ src.size := by
      unfold RuntimePathStop.originalSpan at got
      split at got
      next kept => exact (kept.2 area (by simp)).1
      next =>
        obtain ⟨_,_,got⟩ := bind_ok got
        obtain ⟨_,_,got⟩ := bind_ok got
        obtain ⟨⟨b⟩,_,_⟩ := bind_ok got
        exact b
    exact ⟨addr,size,area,ha,hs,hp,bound,eq.symm.trans (poolCells_emitted valid bound)⟩
  next => contradiction

private theorem collectRight
    {old new : κ → List α → Except String (ForInStep (List α))} {L R : α → β}
    {get : (i : κ) → Except String (Item old new L R i)} {P : α → Prop}
    (one : ∀ i p, get i = .ok p → P p.right)
    {items : List κ} {xs ys : List α} {agree : xs.map L=ys.map R}
    {out : Ordered old new L R items xs ys} (prior : ∀ x ∈ ys, P x)
    (h : gather get items xs ys agree=.ok out) : ∀ x ∈ out.right, P x := by
  induction items generalizing xs ys with
  | nil => cases h; exact prior
  | cons i rest ih =>
    rw [gather] at h
    obtain ⟨p,seen,h⟩ := bind_ok h
    obtain ⟨q,rec,h⟩ := bind_ok h
    cases h
    apply ih (h:=rec)
    intro x mem
    rcases List.mem_append.mp mem with old | last
    · exact prior x old
    · obtain rfl := List.mem_singleton.mp last; exact one i p seen

private theorem pairPool {judge : (r : RuntimeRead src xs v layers i) → (t : RuntimeRead src ys v layers i) →
    Except String (PLift (RoleOutcome.left text force r.rows r.refs=RoleOutcome.right t.rows t.refs))}
    (h : PairedRuntime.runtimePair src xs ys lx ly v layers i text force judge=.ok p) :
    PoolElection src ys v p.after := by
  unfold PairedRuntime.runtimePair at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨r,_,h⟩ := bind_ok h
  obtain ⟨t,seen,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  unfold PairedRuntime.fromReads at h
  iterate 5 obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact sourcePool seen

private theorem worldPools {worlds : List NameWalk.World} {judge : (l : List LoadPages) → (i : Nat) →
    (r : RuntimeRead src xs v l i) → (t : RuntimeRead src ys v l i) →
    Except String (PLift (RoleOutcome.left text force r.rows r.refs=RoleOutcome.right t.rows t.refs))}
    {p : Ordered (worldStep v (emit src xs)) (worldStep v (emit src ys))
      (fieldWorld (RoleOutcome.left text force)) (fieldWorld RoleOutcome.right) worlds [] []}
    (h : pairedWorlds force src text xs ys v lx ly worlds judge=.ok p) :
    ∀ w ∈ p.right, ∀ t ∈ w.2, PoolElection src ys v t := by
  unfold pairedWorlds at h
  apply collectRight (P:=fun w => ∀ t ∈ w.2, PoolElection src ys v t) (h:=h) (prior:=by simp)
  intro w item read
  obtain ⟨rows,run,read⟩ := bind_ok read
  cases read
  apply collectRight (P:=PoolElection src ys v) (h:=run) (prior:=by simp)
  intro i it hit
  obtain ⟨pair0,prod,hit⟩ := bind_ok hit
  cases hit
  exact pairPool prod

theorem callbackPools (h : CacheFitImage.TwoMode.sourceModePairAt
    (force:=force) (src:=src) (text:=text) q valid v tableEq=.ok result) :
    ∀ w ∈ result.2.1.worlds, ∀ t ∈ w.2,
      PoolElection src (q.a.f.plan.words++q.b.x.val) q.b.v t := by
  unfold CacheFitImage.TwoMode.sourceModePairAt at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨⟨_,_,_⟩,fit,h⟩ := bind_ok h
  cases h
  unfold selectSchedulesMode at fit
  iterate 5 obtain ⟨_,_,fit⟩ := bind_ok fit
  obtain ⟨_,got,fit⟩ := bind_ok fit
  cases fit
  exact worldPools got
end FitRights
#print axioms FitRights.callbackPools
