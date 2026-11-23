import Init.Data.ByteArray.Lemmas
import Init.Data.Nat.Div.Lemmas
example (pos va q small : Nat) (h : small ∣ q) (same : pos % q = va % q) :
    pos % small = va % small := by
  simpa [Nat.mod_mod_of_dvd _ h] using congrArg (· % small) same
example (a b : ByteArray) {i : Nat} (h : i < a.size) :
    (a ++ b)[i]'(by simp; omega) = a[i] := ByteArray.getElem_append_left h
#check Nat.div_mul_le_self
#check ByteArray.getElem_extract
