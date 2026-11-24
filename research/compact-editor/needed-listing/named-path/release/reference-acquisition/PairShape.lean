import Roster

/-- For the two promised roles, checking requested spellings in the shape is redundant.
The actual string-index checks remain separate, even when the requested bytes coincide. -/
theorem pairShape (rows : List (Nat × Nat)) (provider path : ByteArray) :
    rows.map (fun r => (r.1, if r.1 = 29 then path else provider)) = [(1,provider),(29,path)] ↔
    rows.map Prod.fst = [1,29] := by
  cases rows with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b rest =>
      cases rest with
      | cons c rest => simp
      | nil => simp <;> grind
#print axioms pairShape
