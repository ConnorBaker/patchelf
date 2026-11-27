import ElfTheory.VersionEdit
import ElfTheory.PoolUses

namespace ElfTheory.Replacement
open Editor.Header NeededRead Acquisition

/-- A changed reference releases its original terminated spelling in the runtime pool.
    Other observations of that storage still participate independently. -/
private def retired (src : ByteArray) (l : Layout) (sub : ByteArray → ByteArray) : List Area :=
  l.refs.filterMap fun r => do
    guard (r.pool == l.pool || r.pool == l.dynamicPool)
    let i ← Word.readAt src r.word.pos r.word.len
    let x ← Indirect.spelling (r.pool.bytes src) i
    guard (VersionEdit.change sub r.role x != x)
    return ⟨r.pool.pos+i,x.size+1⟩

/-- Only original zeros and retiring spellings offer new string storage.
    Keep the first and last pool bytes and every unrelated nonzero pool byte. -/
def retained (src : ByteArray) (l : Layout) (sub : ByteArray → ByteArray) : List Nat :=
  let released := retired src l sub
  (List.range' l.pool.pos l.pool.len).filter fun i =>
    i == l.pool.pos || i+1 == l.pool.stop ||
    (src[i]?.getD 0 != 0 && !released.any fun a => a.pos ≤ i && i < a.stop)

abbrev Reader (α : Type) := Nat → Layout → Query (Except String α)

def observe (read : Reader α) (src : ByteArray) := do
  let l ← VersionOwners.Runtime.route src
  ((read src.size l).run src).toOption

abbrev Retention := ByteArray → Layout → (ByteArray → ByteArray) → List Nat

/-- The actual consumer supplies the additional original spans through its reads. -/
def applyWith? (keep : Retention) (read : Reader α) (src : ByteArray) (sub : ByteArray → ByteArray) : Option ByteArray := do
  let l ← VersionOwners.Runtime.route src
  let q := read src.size l
  let _ ← (q.run src).toOption
  NeededPool.Family.realize? src {l with frame := q.spans src ++ l.frame}
    l.refs (VersionEdit.demand (VersionEdit.change sub)) ⟨0,l.pool.len⟩ (keep src l sub)

/-- Source feasibility concerns the input alone, including the observation that the
    ordinary command interprets in addition to the mutable declarations. -/
def SourceWith (keep : Retention) (read : Reader α) (src : ByteArray) (sub : ByteArray → ByteArray) : Prop :=
  ∃ l ns, VersionOwners.Runtime.route src = some l ∧ (read src.size l).run src = .ok ns ∧
    NeededPool.Family.Source src {l with frame := (read src.size l).spans src ++ l.frame}
      l.refs (VersionEdit.demand (VersionEdit.change sub)) ⟨0,l.pool.len⟩ (keep src l sub)

theorem applyWith_iff {keep : Retention} {read : Reader α} : (applyWith? keep read src sub).isSome ↔ SourceWith keep read src sub := by
  cases r : VersionOwners.Runtime.route src with
  | none => simp [applyWith?,SourceWith,r]
  | some l =>
    cases h : (read src.size l).run src <;>
      simp [applyWith?,SourceWith,r,h,Except.toOption,NeededPool.Family.realizes_iff]

theorem realizesWith {keep : Retention} {read : Reader α} (h : SourceWith keep read src sub) :
    ∃ out xs ns, applyWith? keep read src sub = some out ∧ out.size = src.size ∧
      VersionOwners.Runtime.observe src = some xs ∧
      VersionOwners.Runtime.observe out = some (xs.map fun (role,x) => (role,VersionEdit.change sub role x)) ∧
      observe read src = some ns ∧ observe read out = some ns ∧
      ∀ l, VersionOwners.Runtime.route src = some l → ∀ i ∈ keep src l sub, out[i]? = src[i]? := by
  obtain ⟨l,ns,r,seen,feasible⟩ := h
  let q := read src.size l
  obtain ⟨out,xs,built,size,frame,held,fresh,before,after⟩ :=
    VersionEdit.from_layout src r (q.spans src) feasible
  have same : q.run out = q.run src := q.locality src out frame
  refine ⟨out,xs,ns,?_,size,before,after,?_,?_,?_⟩
  · simpa [applyWith?,r,seen,Except.toOption,q] using built
  · simp [observe,r,seen,Except.toOption]
  · change (read src.size l).run out = (read src.size l).run src at same
    simp [observe,fresh,size,same,seen,Except.toOption]
  · simpa only [r,Option.some.injEq,forall_eq'] using held

abbrev apply? (read : Reader α) := applyWith? retained read
abbrev Source (read : Reader α) := SourceWith retained read

theorem apply_iff {read : Reader α} : (apply? read src sub).isSome ↔ Source read src sub := applyWith_iff

theorem realizes {read : Reader α} (h : Source read src sub) : type_of% (realizesWith h) := realizesWith h

/-- Ordinary relocation needs only the file and name substitution. -/
def edit? (src : ByteArray) (sub : ByteArray → ByteArray) := apply? PoolUses.query src sub

def replace? (src old newName : ByteArray) :=
  edit? src (fun x => if x = old then newName else x)

end ElfTheory.Replacement
