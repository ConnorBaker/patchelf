import Survivors
import TableIdentity
import Mathlib.Logic.Equiv.Fin.Basic
namespace CacheErase

structure FiniteRows (src : ByteArray) where
  original : Certified src
  count : Nat
  cache : Fin (count+1)
  compact : (i : Nat) → i ∈ declaredTables original.original → Fin count
  law : ∀ i hi, (cache.succAbove (compact i hi)).val = i ∧
    (compact i hi).val = (if i > original.cache then i-1 else i)

/-- Use the acquired original symbol-table identity itself to compute its new finite index. -/
def finite (src : ByteArray) : Except String (FiniteRows src) := do
  let w ← qualify src
  let n := w.count - 1
  have size : n+1 = w.count := by have := w.cacheBound; dsimp [n]; omega
  have hc : w.cache < n+1 := size ▸ w.cacheBound
  have hr : ∀ i ∈ declaredTables w.original, i < n+1 := size ▸ w.rowBound
  let cache : Fin (n+1) := ⟨w.cache,hc⟩
  let original := fun i hi => (⟨⟨i,hr i hi⟩,fun h =>
    w.separate i hi (congrArg Fin.val h)⟩ : {k : Fin (n+1) // k ≠ cache})
  let compact := fun i hi => (finSuccAboveEquiv cache).symm (original i hi)
  return ⟨w,n,cache,compact,fun i hi => by
    have embed := congrArg (fun x : {k : Fin (n+1) // k ≠ cache} => x.val)
      ((finSuccAboveEquiv cache).apply_symm_apply (original i hi))
    change cache.succAbove (compact i hi) = (original i hi).val at embed
    have wire := retainedTableIndex cache (compact i hi)
    rw [embed] at wire
    exact ⟨congrArg Fin.val embed,wire.symm⟩⟩
end CacheErase
