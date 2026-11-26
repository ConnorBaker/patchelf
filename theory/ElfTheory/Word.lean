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

def value (file : Nat → UInt8) (pos : Nat) := valueAt file pos 8
def request (pos value : Nat) := requestAt pos value 8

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

theorem request_iff (file : Nat → UInt8) (pos v : Nat) (h : v < 2^64) :
    Satisfies (request pos v) file ↔ value file pos = v := requestAt_iff file pos v 8 h

theorem mem_requestAt (pos v n : Nat) (h : (.inl i,b) ∈ requestAt pos v n) : pos ≤ i ∧ i < pos+n := by
  induction n generalizing pos v with
  | zero => simp [requestAt] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := ih _ _ h; omega

theorem mem_request (h : (.inl i,b) ∈ request pos v) : pos ≤ i ∧ i < pos+8 := mem_requestAt _ _ _ h

theorem coordinate_of_memAt (h : d ∈ requestAt pos v n) : ∃ i, d.1 = .inl i := by
  induction n generalizing pos v with
  | zero => simp [requestAt] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨pos,rfl⟩
    · exact ih h

theorem coordinate_of_mem (h : d ∈ request pos v) : ∃ i, d.1 = .inl i := coordinate_of_memAt h

theorem requestAt_consistent (pos v n : Nat) : Consistent (requestAt pos v n) := by
  induction n generalizing pos v with
  | zero => simp [requestAt,Consistent]
  | succ n ih =>
    have away : ∀ d ∈ requestAt (pos+1) (v/256) n, d.1 ≠ .inl pos := by
      rintro ⟨p,b⟩ hd rfl
      have := mem_requestAt _ _ _ hd; omega
    have tail := ih (pos+1) (v/256)
    simp only [Consistent,requestAt,List.mem_cons,forall_eq_or_imp] at *
    grind [Sum.isLeft]

theorem request_consistent (pos v : Nat) (_ : v < 2^64) : Consistent (request pos v) :=
  requestAt_consistent ..

theorem valueAt_lt (file : Nat → UInt8) (pos n : Nat) : valueAt file pos n < 256^n := by
  induction n generalizing pos with
  | zero => simp [valueAt]
  | succ n ih =>
    have bound := (file pos).toNat_lt
    have smaller := ih (pos+1)
    simp only [valueAt,Nat.pow_succ]
    omega

theorem value_lt (file : Nat → UInt8) (pos : Nat) : value file pos < 2^64 := valueAt_lt file pos 8

theorem readAt_lt (h : readAt src pos n = some v) : v < 256^n := by
  unfold readAt at h
  split at h
  · exact Option.some.inj h ▸ valueAt_lt _ _ _
  · contradiction

theorem read_lt (h : read src pos = some v) : v < 2^64 := readAt_lt h

theorem readAt_iff (h : v < 256^n) : readAt src pos n = some v ↔
    pos+n ≤ src.size ∧ Satisfies (requestAt pos v n) (fun i => src[i]?.getD 0) := by
  simp only [requestAt_iff _ _ _ _ h,readAt]
  split <;> simp_all <;> omega

theorem read_iff (h : v < 2^64) : read src pos = some v ↔
    pos+8 ≤ src.size ∧ Satisfies (request pos v) (fun i => src[i]?.getD 0) := readAt_iff h

theorem frameAt (file : Nat → UInt8) (pos v i n : Nat) (outside : i < pos ∨ pos+n ≤ i) :
    update (requestAt pos v n) file i = file i :=
  unchanged _ _ _ fun _ h => by have := mem_requestAt _ _ _ h; omega

theorem frame (file : Nat → UInt8) (pos v i : Nat) (outside : i < pos ∨ pos+8 ≤ i) :
    update (request pos v) file i = file i := frameAt _ _ _ _ _ outside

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

theorem read_header (src : ByteArray) (pos : Nat) :
    (Editor.Header.word src pos 8 false).toOption = read src pos := readAt_header src pos (.inr rfl)

end ElfTheory.Word
