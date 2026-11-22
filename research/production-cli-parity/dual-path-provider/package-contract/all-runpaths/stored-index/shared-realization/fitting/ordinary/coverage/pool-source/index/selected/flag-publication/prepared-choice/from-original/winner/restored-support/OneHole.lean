import Patchelf.Elf.FileTrailer
import Patchelf.Elf.ClassDynamicRows
open Patchelf Elf ClassView FileTrailer
namespace Restored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def patched (src body : ByteArray) (r : Interval) :=
  src.copySlice r.start body r.start (r.stop-r.start)
structure CopyAt (src body : ByteArray) (r : Interval) : Prop where
  order : r.start ≤ r.stop
  source : r.stop ≤ src.size
  dest : r.stop ≤ body.size

theorem patched_size (h : CopyAt src body r) : (patched src body r).size=body.size := by
  obtain ⟨order,source,dest⟩ := h
  simp only [patched,ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract, ByteArray.size_data]
  omega

end Restored
