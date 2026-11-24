import Roster
open Editor Editor.Dynamic Editor.Header
open private Operand Operand.role Operand.index Role.isPath from Editor.Dynamic

example (pre : ByteArray) (free : Nat) (ops : List Operand) :
    (∀ op ∈ ops, Fit.Covered pre free op) ↔ (∀ op ∈ ops,
      if Role.isPath (Operand.role op) then Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
      else (StringPool.lookup pre (Operand.index op)).isOk = true ∨ pre.size+free ≤ Operand.index op) := by
  apply forall_congr'; intro op; apply forall_congr'; intro _
  unfold Fit.Covered
  split
  · rfl
  cases StringPool.lookup pre (Operand.index op) <;> simp [Except.isOk, Except.toBool]

example {α} (rs : List α) (split : Nat) (r : α) (hr : rs[split]? = some r) :
    rs = rs.take split ++ r :: rs.drop (split+1) :=
  (List.take_append_drop split rs).symm.trans (by rw [List.drop_eq_getElem?_toList_append, hr]; rfl)
example (pool old post : ByteArray) (i : Nat)
    (h : pool = pool.extract 0 i ++ old.push 0 ++ post) :
    i = (pool.extract 0 i).size := by
  have len := congrArg ByteArray.size h
  simp [ByteArray.size_extract] at len ⊢
  omega

example (src : ByteArray) (a : Area) :
    src.extract 0 a.pos ++ a.bytes src ++ src.extract a.stop src.size = src := by
  simp [Area.bytes, Nat.max_eq_right (show a.pos ≤ a.stop from Nat.le_add_right _ _)]
