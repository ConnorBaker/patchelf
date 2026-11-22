import Point
import Patchelf.Elf.FileTrailer
open Patchelf Elf ClassView LoadTail FileTrailer
namespace TrailerPad

def padded (body : ByteArray) (g : Nat) : ByteArray := body ++ ⟨Array.replicate g 0⟩

def minimum (trailer : ByteArray) (width : Nat) : Nat :=
  (trailer.data.findIdx? (· != 0)).elim 0 (width - ·)

/-- Actual FileTrailer.restore for supported changed bodies and an intact true trailer. -/
theorem restored (changed : (b == parts.body) = false)
    (cut : parts.body.size ≤ src.size) (empty : parts.holes.filter (hasData src) = #[])
    (parsed : parse b = .ok pe) (inside : (ownership b pe.elf).stop ≤ b.size) :
    restore src old parts b = .ok (b ++ src.extract parts.body.size src.size) := by
  unfold restore
  by_cases full : parts.body.size = src.size
  · simp [changed, empty, full, bind, Except.bind, pure, Except.pure]
  · simp [changed, empty, full, parsed, Except.mapError, bind, Except.bind, pure, Except.pure,
      Nat.not_lt_of_ge inside, ByteArray.copySlice_eq_append,
      show parts.body.size+(src.size-parts.body.size)=src.size by omega]

private theorem wire (b t : ByteArray) (g i : Nat) :
    (((padded b g ++ t)[b.size+i]?).getD 0) =
      if i < g then 0 else (t.data[i-g]?).getD 0 := by
  change (((padded b g ++ t).data[b.size+i]?).getD 0) = _
  rw [padded, ByteArray.data_append, ByteArray.data_append, Array.append_assoc,
     Array.getElem?_append_right (by simp [ByteArray.size_data])]
  simp only [ByteArray.size_data, Nat.add_sub_cancel_left]
  split <;> rename_i h
  · rw [Array.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [Array.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

theorem zero_window_iff (b t : ByteArray) (g k : Nat) :
    (∀ i < k, ((padded b g ++ t)[b.size+i]?).getD 0 = 0) ↔ minimum t k ≤ g := by
  simp only [wire, minimum]
  cases found : t.data.findIdx? (· != 0) with
  | none =>
    simp only [Option.elim_none, Nat.zero_le, iff_true]
    intro i _
    split <;> try rfl
    have h := Array.of_findIdx?_eq_none found (i-g)
    cases e : t.data[i-g]? <;> simp_all
  | some j =>
    obtain ⟨bound,hit,prior⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    simp only [Option.elim_some]
    constructor
    · intro h
      by_cases done_ : k-j ≤ g
      · exact done_
      exfalso
      have hh := h (g+j) (by omega)
      simp [Nat.not_lt_of_ge (Nat.le_add_right g j)] at hh
      simp only [getElem?_pos t.data j bound, Option.getD_some] at hh
      simp [hh] at hit
    · intro h i hi
      split <;> try rfl
      have hji : i-g<j := by omega
      rw [getElem?_pos t.data (i-g) (Nat.lt_trans hji bound)]
      simpa using prior (i-g) hji

theorem point_file (e : initialByte ls x = .file pos)
    (page : pos < Layout.roundUp file.size 4096) :
    point file ls x = .ok ((file[pos]?).getD 0) := by
  unfold point initialOffset
  rw [e]
  by_cases h : pos < file.size
  · simp [h,bind,Except.bind,pure,Except.pure]
  · simp [h,need,page,bind,Except.bind,pure,Except.pure,getElem?_neg]

end TrailerPad
#print axioms TrailerPad.zero_window_iff
#print axioms TrailerPad.restored
#print axioms TrailerPad.point_file
