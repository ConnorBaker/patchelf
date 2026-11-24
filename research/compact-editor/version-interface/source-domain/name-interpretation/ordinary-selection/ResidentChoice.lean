import Resident
open Editor
open private atIndex stored from Editor.StringPool

/-- For an unflagged ordinary assignment, unchanged pool length recovers both the
    exact original bytes and the independent resident reader's chosen index. -/
theorem residentChoice (pool name : ByteArray) (i : Nat) (clean : 0 ∉ name.data)
    (fits : (StringPool.internAt pool i name clean).bytes.size = pool.size) :
    (StringPool.internAt pool i name clean).bytes = pool ∧
    Resident.firstStored pool i name = some (StringPool.internAt pool i name clean).index := by
  cases hit : atIndex pool name i <|> stored pool name with
  | none =>
    simp [StringPool.internAt,hit] at fits
  | some pair =>
    obtain ⟨k,ok⟩ := pair
    simp [Resident.firstStored,StringPool.internAt,hit]
