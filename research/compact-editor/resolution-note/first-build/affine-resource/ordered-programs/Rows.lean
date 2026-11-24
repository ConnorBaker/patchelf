import Affine
open Editor Header
namespace Affine
/-- Retained windows on either side of the program row inserted by Layout.realize. -/
theorem beforeCut (table row : ByteArray) {cut i j : Nat} (whole : cut ≤ table.size) (hi : j ≤ cut) :
    (insertRow table row cut).extract i j = table.extract i j := by
  unfold insertRow
  rw [ByteArray.extract_append,ByteArray.extract_append,ByteArray.extract_extract]
  simp only [ByteArray.size_append,ByteArray.size_extract,Nat.sub_zero,Nat.min_eq_left whole,Nat.zero_add,
    Nat.min_eq_left hi,Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le (Nat.le_trans hi (Nat.le_add_right ..))]
  have empty (b : ByteArray) (n : Nat) : b.extract n 0 = .empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
  simp only [empty,ByteArray.append_empty]
theorem afterCut (table row : ByteArray) {cut i j : Nat} (whole : cut ≤ i) (hi : j ≤ table.size) (range : i ≤ j) :
    (insertRow table row cut).extract (i+row.size) (j+row.size) =
      table.extract i j := by
  let pre := table.extract 0 cut ++ row
  have size : pre.size = cut+row.size := by simp [pre,Nat.min_eq_left (by omega : cut ≤ table.size)]
  change (pre ++ table.extract cut table.size).extract _ _ = _
  rw [ByteArray.extract_append,ByteArray.extract_extract]
  have no : pre.extract (i+row.size) (j+row.size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [no,size,ByteArray.empty_append]
  congr 1 <;> omega
end Affine
