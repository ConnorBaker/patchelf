import PlacedFields
open Patchelf Elf ClassView
namespace Fields.Columns
theorem original_prefix_byte {src : ByteArray} (lt : j < n) : (src.extract 0 n)[j]? = src[j]? := by
  by_cases inside : j < src.size
  · have exists' : j < (src.extract 0 n).size := by simp [ByteArray.size_extract]; omega
    rw [getElem?_pos (src.extract 0 n) j exists',getElem?_pos src j inside]
    simp [ByteArray.getElem_extract]
  · have outside : ¬ j < (src.extract 0 n).size := by simp [ByteArray.size_extract]; omega
    rw [getElem?_neg (src.extract 0 n) j outside,getElem?_neg src j inside]

theorem identify_prefix {src : ByteArray} (long : 7 ≤ n) : identify (src.extract 0 n) = identify src := by
  have small : min 4 n = 4 := Nat.min_eq_left (by omega)
  simp only [identify,ByteArray.extract_extract,Nat.zero_add,small,original_prefix_byte (show 4 < n by omega),
    original_prefix_byte (show 5 < n by omega),original_prefix_byte (show 6 < n by omega)]


end Fields.Columns
