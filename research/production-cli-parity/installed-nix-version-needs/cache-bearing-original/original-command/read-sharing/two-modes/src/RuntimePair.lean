import WorldAcquisition
import RoleOutcome
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname CacheRoles
namespace PairedRuntime

private theorem bindIf (p : Prop) [Decidable p] (a b : Except String α) (k : α → Except String β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by split <;> rfl

theorem roleStep (v : View) (bs : ByteArray) layers origin (stack : List PathNameRole) :
    runtimeStep v bs layers origin stack = (do
      let role ← runtimeRole v bs layers origin
      return .yield (stack ++ [role])) := by
  cases ex : (v.dynamicExtents bs origin)[0]? <;>
    simp only [ex,runtimeStep,runtimeRole,symbolNames,tableNames,bounds,bind_assoc,pure_bind,bind_pure,bindIf] <;> rfl

private theorem roleAt (r : RuntimeRead src ws v layers i)
    (live : ActiveRole v.format v src (emit src ws) layers r.rows r.rows raw r.pool)
    (has : r.rows.any (fun row => row.1 == 6) = true)
    (source : symbolNames v src layers live.addr live.counts raw = .ok names) (stack : List PathNameRole) :
    runtimeStep v (emit src ws) layers i stack =
      .ok (.yield (stack ++ [⟨r.extent,i,layers,r.rows,r.pool,names,r.refs,live.counts.uses⟩])) := by
  have target := (symbolNames_eq live).symm.trans source
  have dim : (⟨r.extent.pos,r.extent.len⟩ : Span) = r.extent := by cases r.extent; rfl
  rw [roleStep]
  by_cases bound : (bounds live.counts).any (fun n => n.any (· > 0)) = true
  · have stride := live.stride bound
    simp [runtimeRole,r.dynamic,r.bounds,r.poolRead,has,live.addrB,live.countB,bound,stride.2,
      target,r.strings,dim,need,bind,Except.bind,pure,Except.pure]
  · simp [runtimeRole,r.dynamic,r.bounds,r.poolRead,has,live.addrB,live.countB,bound,
      target,r.strings,dim,bind,Except.bind,pure,Except.pure]

structure RuntimePair (src : ByteArray) (xs ys : Words) (v : View) (layers : List LoadPages)
    (origin : Nat) (text : ByteArray) (force : Bool) where
  before : PathNameRole
  after : PathNameRole
  oldRead : ∀ stack, runtimeStep v (emit src xs) layers origin stack = .ok (.yield (stack ++ [before]))
  newRead : ∀ stack, runtimeStep v (emit src ys) layers origin stack = .ok (.yield (stack ++ [after]))
  effect : (before.symbols,RoleOutcome.left text force before.rows before.strings) =
    (after.symbols,RoleOutcome.right after.rows after.strings)

def fromReads (r : RuntimeRead src xs v layers i) (t : RuntimeRead src ys v layers i)
    (path : RoleOutcome.left text force r.rows r.refs = RoleOutcome.right t.rows t.refs) :
    Except String (RuntimePair src xs ys v layers i text force) := do
  let ⟨has⟩ ← demand (r.rows.any (fun row => row.1 == 6) = true ∧
    t.rows.any (fun row => row.1 == 6) = true) "runtime role lacks symbols"
  let ⟨oldPool,a⟩ ← activeNames r
  let ⟨newPool,b⟩ ← activeNames t
  let ⟨key⟩ ← demand (a.addr = b.addr ∧ bounds a.counts = bounds b.counts ∧ oldPool = newPool)
    "original runtime symbol inputs differ"
  let ⟨names,seen⟩ ← marked (symbolNames v src layers a.addr a.counts oldPool)
  have same : symbolNames v src layers a.addr a.counts oldPool =
      symbolNames v src layers b.addr b.counts newPool := by simp only [symbolNames,key.1,key.2.1,key.2.2]
  return ⟨_,_,roleAt r a has.1 seen,roleAt t b has.2 (same.symm.trans seen),Prod.ext rfl path⟩

def runtimePair (src : ByteArray) (xs ys : Words) (validX : Licensed src xs [])
    (validY : Licensed src ys []) (v : View) (layers : List LoadPages) (i : Nat) (text : ByteArray) (force : Bool)
    (judge : (r : RuntimeRead src xs v layers i) → (t : RuntimeRead src ys v layers i) →
      Except String (PLift (RoleOutcome.left text force r.rows r.refs = RoleOutcome.right t.rows t.refs))) :
    Except String (RuntimePair src xs ys v layers i text force) := do
  let (_,rows) ← v.mappedDynamic src layers i
  let r ← runtimeRead src xs validX v layers i rows.size
  let t ← runtimeRead src ys validY v layers i rows.size
  let ⟨path⟩ ← judge r t
  fromReads r t path
end PairedRuntime
#print axioms PairedRuntime.runtimePair
