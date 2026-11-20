import TableIdentity
namespace CacheErase
/-- When the removed row has a non-last representation, the library computes the inverse. -/
theorem nonlastWire (p : Fin n) (old : Fin (n+1)) (h : old ≠ p.castSucc) :
    (p.predAbove old).val = (if old.val > p.val then old.val - 1 else old.val) := by
  have result := (retainedTableIndex p.castSucc (p.predAbove old)).symm
  rwa [Fin.succAbove_predAbove h] at result

/-- A successor hole includes deletion of the last row. -/
theorem successorWire (p : Fin n) (old : Fin (n+1)) (h : old ≠ p.succ) :
    (p.predAbove old).val = (if old.val > p.succ.val then old.val - 1 else old.val) := by
  have result := (retainedTableIndex p.succ (p.predAbove old)).symm
  rwa [Fin.succ_succAbove_predAbove h] at result

theorem embedThenCompact (p i : Fin n) : p.predAbove (p.castSucc.succAbove i) = i :=
  Fin.predAbove_succAbove p i

theorem lastEmbedsIdentically (i : Fin n) : (Fin.last n).succAbove i = i.castSucc :=
  Fin.succAbove_last_apply i

end CacheErase
