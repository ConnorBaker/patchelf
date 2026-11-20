import IndexBindings
namespace FinTrial
/-- Exact executable shape of Mathlib Fin.succAbove, without its import cone. -/
def succAbove (p : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.castSucc < p then i.castSucc else i.succ

theorem value (p : Fin (n+1)) (i : Fin n) :
    (succAbove p i).val = CacheRoles.originalIndex p.val i.val := by
  unfold succAbove CacheRoles.originalIndex
  split <;> simp_all [Fin.lt_def]

theorem reference (xs : Array α) (shape : xs.size=n+1) (p : Fin (n+1)) (i : Fin n) :
    (xs.eraseIdx p.val (by omega))[i.val]? = xs[(succAbove p i).val]? := by
  rw [value]
  exact CacheRoles.compact_reference xs p.val i.val (by omega)

-- A checked Fin conversion must retain the Option failure, never clamp or wrap.
def checked (n removed compact : Nat) : Option Nat := do
  if hr : removed < n+1 then
    if hi : compact < n then return (succAbove ⟨removed,hr⟩ ⟨compact,hi⟩).val
    else none
  else none

example : (#[10,20,30].eraseIdx 1)[2]? = none := by simp
example : checked 2 1 2 = none := by decide
-- Fin.ofNat introduces modulo, changing the actual optional read.
example : (#[10,20,30].eraseIdx 1)[(Fin.ofNat 2 2).val]? = some 10 := by simp [Fin.ofNat]
#print axioms reference
end FinTrial
