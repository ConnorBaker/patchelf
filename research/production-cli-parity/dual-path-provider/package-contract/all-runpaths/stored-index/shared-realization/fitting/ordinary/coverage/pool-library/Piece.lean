import Mathlib.Data.Set.Piecewise

open Set

theorem retained_iff {ι β : Type*} (writes reads : Set ι) [DecidablePred (· ∈ writes)] (new old : ι → β) :
    EqOn (writes.piecewise new old) old reads ↔ EqOn new old (reads ∩ writes) := by
  rw [Set.eqOn_piecewise]
  simp [Set.EqOn]

theorem bytes_iff (src b : ByteArray) (p lo len : Nat) :
    (∀ j : Fin b.size, lo ≤ p+j → p+j < lo+len → src[p+j]? = some b[j.val]) ↔
    Set.EqOn (fun j : Fin b.size => src[p+j]?) (fun j => some b[j.val])
      {j | lo ≤ p+j ∧ p+j < lo+len} := by
  simp [Set.EqOn, and_imp]

def localCheck (src b : ByteArray) (p lo len : Nat) :
    Decidable (Set.EqOn (fun j : Fin b.size => src[p+j]?) (fun j => some b[j.val])
      {j | lo ≤ p+j ∧ p+j < lo+len}) := by
  unfold Set.EqOn
  infer_instance

#print axioms retained_iff
#print axioms bytes_iff
#print axioms localCheck
