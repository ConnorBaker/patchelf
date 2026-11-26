import ElfTheory.Coordinates
import Editor.Header
import Init.Data.Range.Lemmas

namespace ElfTheory.Word
open Coordinates

def valueAt (file : Nat → UInt8) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (file pos).toNat + 256 * valueAt file (pos+1) n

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
  | zero => simp_all [Satisfies,requestAt,valueAt]
  | succ n ih =>
    have small : v/256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using h)
    simp only [requestAt,Satisfies,List.mem_cons,forall_eq_or_imp,Probe.read,Sum.elim_inl,valueAt]
    change (file pos = v.toUInt8 ∧ Satisfies _ file) ↔ _
    rw [ih _ _ small]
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

theorem valueAt_lt (file : Nat → UInt8) (pos n : Nat) : valueAt file pos n < 256^n := by
  induction n generalizing pos with
  | zero => simp [valueAt]
  | succ n ih =>
    have bound := (file pos).toNat_lt
    have smaller := ih (pos+1)
    simp only [valueAt,Nat.pow_succ]
    omega

/-- Agreement with the ordinary endian-aware reader for both ELF64 operand widths. -/
theorem readAt_header (src : ByteArray) (pos : Nat) (width : n = 4 ∨ n = 8) :
    (Editor.Header.word src pos n false).toOption = readAt src pos n := by
  by_cases h : pos+n ≤ src.size
  · have byte (j : Nat) (hj : j < n) :
        src[pos+j]! = src[pos+j]?.getD 0 := by
      have ok : pos+j < src.size := by omega
      simp [ok]
    have zero := byte 0 (by omega)
    simp only [Nat.add_zero] at zero
    rcases width with rfl | rfl <;>
      simp [Editor.Header.word,readAt,h,show ¬_ > src.size from Nat.not_lt.mpr h,
        Std.Legacy.Range.forIn_eq_forIn_range',List.range'_succ,pure,Except.pure,bind,Except.bind,Nat.add_assoc,
        Except.toOption,valueAt,byte,zero] <;> omega
  · simp only [Editor.Header.word,ite_eq_left (show pos+n > src.size by omega),readAt,ite_eq_right h]
    rfl

end ElfTheory.Word
