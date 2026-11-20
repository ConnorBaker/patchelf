module
import all Std.Data.ByteSlice
import Patchelf.Elf.MappedPathSet
theorem slice_extract_match (pool word : ByteArray) (i : Nat) (h : i+word.size ≤ pool.size) :
    ((ByteSlice.ofByteArray pool).slice i (i+word.size)).beq (ByteSlice.ofByteArray word) =
      (pool.extract i (i+word.size) == word) := by
  simp [ByteSlice.beq,ByteSlice.toByteArray,ByteSlice.ofByteArray,ByteSlice.slice,
    ByteSlice.size,ByteSlice.start,ByteSlice.stop,ByteSlice.byteArray,
    Nat.min_eq_left (show i ≤ pool.size by omega),Nat.min_eq_left h,h]
