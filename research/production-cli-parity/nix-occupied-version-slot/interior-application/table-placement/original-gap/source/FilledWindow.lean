import Patchelf.Elf.FileTrailer
open Patchelf.Elf
namespace FixedOrigin
def Separate (p n a k : Nat) : Prop := k = 0 ∨ p+n ≤ a ∨ a+k ≤ p
instance : Decidable (Separate p n a k) := by unfold Separate; infer_instance

theorem fill_size {src dst : ByteArray} (s : p+n ≤ src.size) (d : p+n ≤ dst.size) :
    (src.copySlice p dst p n).size = dst.size := by
  simp only [ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,ByteArray.size_data]
  omega

theorem fill_window {src dst : ByteArray} (s : p+n ≤ src.size) (d : p+n ≤ dst.size)
    (room : a+k ≤ dst.size) (apart : Separate p n a k) :
    (src.copySlice p dst p n).extract a (a+k) = dst.extract a (a+k) := by
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa [fill_size s d] using room) room).2
  intro i hi
  unfold Separate at apart
  simp only [ByteArray.copySlice_eq_append, ByteArray.getElem_eq_getElem_data,
    ByteArray.data_append,ByteArray.data_extract,Array.getElem_append,Array.getElem_extract,
    Array.size_append,Array.size_extract,ByteArray.size_data,Nat.sub_zero]
  grind
end FixedOrigin
#print axioms FixedOrigin.fill_window
