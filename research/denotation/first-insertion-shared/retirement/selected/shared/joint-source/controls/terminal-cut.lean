import Editor.DynamicPrefixProof
open Editor Header Dynamic

/-- A final one-row suffix retains both words, for any value carried by DT_NULL. -/
theorem insertAtTerminator (q : SourceCut src) (row : WordRow) (t : Nat) (stop : q.ys = [(0,t)])
    (active : row.1 ≠ 0) (tag : row.1 < 256^(format src).width) (operand : row.2 < 256^(format src).width) :
    prefixWords src = .ok (q.xs ++ [(0,t)]) ∧ prefixWords (q.output row) = .ok (q.xs ++ [row,(0,t)]) ∧
    ∀ worlds, q.permits row worlds → insertPrefix src q.table.2 q.site.table.2 q.site.entry
      (q.xs ++ [(0,t)]) [row] worlds q.xs.length = .ok (q.output row) := by
  simpa only [stop] using q.insert row active tag operand
