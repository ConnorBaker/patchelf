import Needed
open Editor CommandLaw
open private line from Main

/-- The baseline loop and the public List.forM action agree on every lookup and IO world. -/
example (rs : List (Except String ByteArray)) :
    writeLines rs = (do for name in rs do line (← IO.ofExcept name)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [writeLines,List.forM_eq_forM,List.forM_cons,List.forIn_cons] at ih ⊢
    simp [ih,bind_assoc]
