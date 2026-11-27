import Editor.StringPool
open Editor

/-- Each successful resident branch would already decode the requested name. -/
example (pool name : ByteArray) (clean : 0 ∉ name.data)
    (absent : ∀ i, StringPool.lookup pool i ≠ .ok name) :
    (StringPool.internAt pool 0 name clean).bytes = pool ++ name.push 0 := by
  unfold StringPool.internAt
  split
  · exact False.elim (absent _ (by assumption))
  · rfl
