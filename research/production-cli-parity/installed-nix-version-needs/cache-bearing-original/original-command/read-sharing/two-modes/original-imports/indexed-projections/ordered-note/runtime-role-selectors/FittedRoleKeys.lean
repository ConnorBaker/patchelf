import RoleSelectors
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk MappedPathSet Patchelf.Research
open CacheRoles CacheRoleMode
namespace ProducerRows

def fitKey (r : PathNameRole) := (r.layers, needs r.rows)

private theorem gathered
    {old new : κ → List α → Except String (ForInStep (List α))} {L R : α → β}
    {get : (i : κ) → Except String (Item old new L R i)} {K : α → γ}
    (one : ∀ i p, get i = .ok p → K p.left = K p.right)
    {items : List κ} {xs ys : List α} {agree : xs.map L=ys.map R}
    {out : Ordered old new L R items xs ys} (same : xs.map K=ys.map K)
    (h : gather get items xs ys agree=.ok out) : out.left.map K=out.right.map K := by
  induction items generalizing xs ys with
  | nil => cases h; exact same
  | cons i rest ih =>
    rw [gather] at h
    obtain ⟨p,seen,h⟩ := bind_ok h
    obtain ⟨q,rec,h⟩ := bind_ok h
    cases h
    exact ih (by simp [same,one i p seen]) rec

private theorem keptFrom {r : RuntimeRead src xs v layers i} {t : RuntimeRead src ys v layers i}
    {p : PairedRuntime.RuntimePair src xs ys v layers i text force}
    {path : RoleOutcome.left text force r.rows r.refs = RoleOutcome.right t.rows t.refs}
    (h : PairedRuntime.fromReads r t path = .ok p) (raw : needs r.rows=needs t.rows) :
    fitKey p.before = fitKey p.after := by
  unfold PairedRuntime.fromReads at h
  iterate 4 obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact Prod.ext rfl raw

private theorem keptPair {src : ByteArray} {xs ys : Words} {v : View} {l : List LoadPages}
    {i : Nat} {force : Bool} {text : ByteArray}
    {judge : (r : RuntimeRead src xs v l i) → (t : RuntimeRead src ys v l i) →
      Except String (PLift (RoleOutcome.left text force r.rows r.refs = RoleOutcome.right t.rows t.refs))}
    {p : PairedRuntime.RuntimePair src xs ys v l i text force}
    {lx : Licensed src xs []} {ly : Licensed src ys []}
    (each : ∀ r t z, judge r t=.ok z → needs r.rows=needs t.rows)
    (h : PairedRuntime.runtimePair src xs ys lx ly v l i text force judge = .ok p) :
    fitKey p.before = fitKey p.after := by
  unfold PairedRuntime.runtimePair at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨r,_,h⟩ := bind_ok h
  obtain ⟨t,_,h⟩ := bind_ok h
  obtain ⟨z,seen,h⟩ := bind_ok h
  exact keptFrom h (each r t z seen)

theorem pairedKeys {force : Bool} {src text : ByteArray} {xs ys : Words} {v : View}
    {lx : Licensed src xs []} {ly : Licensed src ys []}
    {judge : (l : List LoadPages) → (i : Nat) → (r : RuntimeRead src xs v l i) → (t : RuntimeRead src ys v l i) →
       Except String (PLift (RoleOutcome.left text force r.rows r.refs = RoleOutcome.right t.rows t.refs))}
    {worlds : List NameWalk.World} {p : Ordered (worldStep v (emit src xs)) (worldStep v (emit src ys))
      (CacheRoleMode.fieldWorld (RoleOutcome.left text force)) (CacheRoleMode.fieldWorld RoleOutcome.right) worlds [] []}
    (test : ∀ l i r t z, judge l i r t = .ok z → needs r.rows=needs t.rows)
    (h : pairedWorlds force src text xs ys v lx ly worlds judge = .ok p) :
    orderedRole fitKey p.left = orderedRole fitKey p.right := by
  unfold pairedWorlds at h
  unfold orderedRole
  apply gathered (same:=rfl) (h:=h)
  intro w item read
  obtain ⟨rows,run,read⟩ := bind_ok read
  cases read
  change (w.1,rows.left.map fitKey) = (w.1,rows.right.map fitKey)
  apply congrArg (Prod.mk w.1)
  apply gathered (same:=rfl) (h:=run)
  intro i it hit
  obtain ⟨pair,prod,hit⟩ := bind_ok hit
  cases hit
  exact keptPair (test _ i) prod

end ProducerRows
