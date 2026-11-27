import SliceRoles
import ElfTheory.PoolUses
import ElfTheory.Removal
namespace CoreRouted
open Editor Editor.Header ElfTheory NeededRead Acquisition
def change (sub : ByteArray → ByteArray) : Role → ByteArray → ByteArray
  | .runpath | .rpath => id
  | .needed | .owner | .linkedOwner => sub

abbrev Slot := Nat × Nat
private def inside (a : Area) (i : Nat) := a.pos ≤ i && i < a.stop

/-- The pool window is relative to DT_STRTAB. Structural reads and subscriptions
    override every write permission, including overlaps with the operand words. -/
def writableBy (l : Layout) (sites : List α) (word : α → Slot) (w : Area) (keep : List Nat) (i : Nat) : Bool :=
  !keep.contains i && !l.frame.any (inside · i) &&
    (if inside l.pool i then inside w (i-l.pool.pos)
     else sites.any fun s => inside ⟨(word s).1,(word s).2⟩ i)

/-- A changed reference releases its original terminated spelling in the runtime pool.
    Other observations of that storage still participate independently. -/
private def retired (src : ByteArray) (l : Layout) (sub : ByteArray → ByteArray) : List Area :=
  l.refs.filterMap fun r => do
    guard (r.pool == l.pool || r.pool == l.dynamicPool)
    let i ← Word.readAt src r.word.pos r.word.len
    let x ← Indirect.spelling (r.pool.bytes src) i
    guard (change sub r.role x != x)
    return ⟨r.pool.pos+i,x.size+1⟩

/-- Only original zeros and retiring spellings offer new string storage.
    Keep the first and last pool bytes and every unrelated nonzero pool byte. -/
def retained (src : ByteArray) (l : Layout) (sub : ByteArray → ByteArray) : List Nat :=
  let released := retired src l sub
  (List.range' l.pool.pos l.pool.len).filter fun i =>
    i == l.pool.pos || i+1 == l.pool.stop ||
    (src[i]?.getD 0 != 0 && !released.any fun a => a.pos ≤ i && i < a.stop)

abbrev Reader (α : Type) := Nat → Layout → Query (Except String α)

abbrev Retention := ByteArray → Layout → (ByteArray → ByteArray) → List Nat

/-- Coalesce neighboring protected bytes. The predicate is the caller's own
    original frame/window rule, including every other pool and every raw subscriber. -/
def protectedAreas (size : Nat) (write : Nat → Bool) : List Area := Id.run do
  let mut stop := 0
  let mut runs := []
  for i in [:size] do
    if write i then
      if stop < i then runs := ⟨stop,i-stop⟩ :: runs
      stop := i+1
  if stop < size then runs := ⟨stop,size-stop⟩ :: runs
  return runs

def apply (keep : Retention) (read : Reader α) (src : ByteArray) (sub : ByteArray → ByteArray) := do
  let l ← VersionOwners.route src
  let q := read src.size l
  let _ ← (q.run src).toOption
  let write := writableBy {l with frame := q.spans src ++ l.frame} l.refs
    (fun r => (r.word.pos,r.word.len)) ⟨0,l.pool.len⟩ (keep src l sub)
  let held := protectedAreas src.size write
  SliceRoles.solve src held l.refs (fun r => change sub r.role)

def replace (src : ByteArray) (sub : ByteArray → ByteArray) := apply retained PoolUses.query src sub
abbrev remove := Removal.edit?
end CoreRouted
