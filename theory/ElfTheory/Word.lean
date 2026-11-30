import ElfTheory.Coordinates
import Editor.Header

namespace ElfTheory.Word
open Coordinates

abbrev valueAt (file : Nat → UInt8) (pos width : Nat) := Editor.Header.scalar (fun i => file (pos+i)) width

def requestAt (pos value : Nat) : Nat → Request Nat UInt8
  | 0 => []
  | n+1 => (.inl pos,value.toUInt8) :: requestAt (pos+1) (value/256) n

/-- A truncated input has no word. All other scalar reads below use these same bytes. -/
def readAt (src : ByteArray) (pos n : Nat) : Option Nat :=
  if pos+n ≤ src.size then some (valueAt (fun i => src[i]?.getD 0) pos n) else none

abbrev read (src : ByteArray) (pos : Nat) := readAt src pos 8

theorem requestAt_iff (file : Nat → UInt8) (pos v n : Nat) (h : v < 256^n) :
    Satisfies (requestAt pos v n) file ↔ valueAt file pos n = v := by
  induction n generalizing pos v with
  | zero => simp_all [Satisfies,requestAt,valueAt,Editor.Header.scalar]
  | succ n ih =>
    have small : v/256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using h)
    simp only [requestAt,Satisfies,List.mem_cons,forall_eq_or_imp,Probe.read,Sum.elim_inl,valueAt,Editor.Header.scalar_succ,Nat.add_zero]
    change (file pos = v.toUInt8 ∧ Satisfies _ file) ↔ _
    rw [ih _ _ small]
    simp only [valueAt,Nat.add_assoc,Nat.add_comm 1]
    have bound := (file pos).toNat_lt
    rw [← UInt8.toNat_inj]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

theorem mem_requestAt (pos v n : Nat) (h : (.inl i,b) ∈ requestAt pos v n) : pos ≤ i ∧ i < pos+n := by
  induction n generalizing pos v with
  | zero => simp [requestAt] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := ih _ _ h; omega

theorem valueAt_lt (file : Nat → UInt8) (pos n : Nat) : valueAt file pos n < 256^n :=
  Editor.Header.scalar_lt _ _

/-- The original scalar read agrees with the ordinary reader for every field width. -/
theorem readAt_header_all (src : ByteArray) (pos n : Nat) :
    (Editor.Header.word src pos n false).toOption = readAt src pos n := by
  unfold Editor.Header.word readAt
  split <;> rfl

-- Preserve the named width argument for callers of the original theorem.
set_option linter.unusedVariables false in
abbrev readAt_header (src : ByteArray) (pos : Nat) (width : n = 4 ∨ n = 8) := readAt_header_all src pos n

end ElfTheory.Word
