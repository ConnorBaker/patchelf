
namespace ElfTheory.Addition

/-- After assigning every original occurrence to its own operand, the remaining
    indices occupy the end of the sequence. This also holds for repeated tags. -/
theorem unchanged_occurrences (tag : Nat) (rows : List Removal.Row) (extra : List Nat) :
    occupants tag rows (NeededRead.values rows tag ++ extra) = rows ++ extra.map (tag,·) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨t,v⟩
    by_cases h : t = tag <;> simp [NeededRead.values,occupants,h] at * <;> exact ih

theorem same_eof_bytes (rows : List Removal.Row) (va size index term : Nat)
    (f : Editor.Header.Format) (table : ByteArray) :
    let xs := rows.dropLast.map fun (t,v) => (t,if t == 5 then va else if t == 10 then size else v)
    DynamicRows.write f table (occupants 29 xs (NeededRead.values xs 29 ++ [index]) ++ [(0,term)]) =
      DynamicRows.write f table (FirstPathSource.active rows va size index ++ [(0,term)]) := by
  simp only [unchanged_occurrences]
  rfl

end ElfTheory.Addition
