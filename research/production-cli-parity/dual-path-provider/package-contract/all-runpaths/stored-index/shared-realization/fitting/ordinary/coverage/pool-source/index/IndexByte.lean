module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf.Elf.StoredNeeded
namespace PoolIndex
def byte (src : ByteArray) (ws : Words) (i : Nat) :=
  src[i]?.map fun b => (assigned ws i).getD b
theorem byte_image (src : ByteArray) (ws : Words) (i : Nat) :
    byte src ws i=(emit src ws)[i]? := by
  by_cases h : i<src.size
  · simp [byte,getElem?_pos src i h,getElem?_pos (emit src ws) i (by simpa using h),at_emit h]
  · simp [byte,getElem?_neg src i h,getElem?_neg (emit src ws) i (by simpa using h)]
end PoolIndex
