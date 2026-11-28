import Mathlib.Data.Nat.ModEq

namespace AlignmentOrder

/-- Bytes before the first of two contiguous payloads, each with its own alignment. -/
def padding? (eof firstWidth firstAlign secondAlign : Nat) : Option Nat :=
  let gap (p n : Nat) := (n - p % n) % n
  let a := gap eof firstAlign
  let b := gap (eof + firstWidth) secondAlign
  if h : a ≡ b [MOD Nat.gcd firstAlign secondAlign] then
    some (Nat.chineseRemainder' h).val
  else none

-- The ELF's registered DT_STRSZ byte permits many widths. None works in this order.
theorem no_pool_first (width : Nat) (sizeByte : width % 256 = 133) :
    ¬ ∃ pos : Nat, pos % 4 = 0 ∧ (pos + width) % 4 = 0 := by omega

#guard padding? 8202 389 1 1 == some 0
#guard padding? 8202 389 1 4 == some 1
#guard padding? 8202 389 4 1 == some 2
#guard padding? 8202 389 4 4 == none
-- Putting the 256-byte interpreter first changes the second congruence.
#guard padding? 8202 256 4 4 == some 2

end AlignmentOrder
