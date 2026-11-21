import Init.Data.Array.InsertIdx
namespace PathPosition

/-- The observation at one fixed active ordinal after a cut, computed from its source rows. -/
theorem readCut (read : α → β) (keep : Array α) (path : α) (cut row : Nat)
    (within : cut ≤ keep.size) :
    ((keep.insertIdx cut path)[row]?).map read =
      if row < cut then keep[row]?.map read else
      if row = cut then some (read path) else keep[row-1]?.map read := by
  rw [Array.getElem?_insertIdx within]
  by_cases h : row < cut <;> by_cases e : row = cut <;> simp [h,e,within]

#print axioms readCut
end PathPosition
