module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions

def assignedWindow (src : ByteArray) (ws : Words) (s : Span) (h : s.pos+s.len ≤ src.size) : ByteArray :=
  ⟨Array.ofFn fun i : Fin s.len => (assigned ws (s.pos+i)).getD (src[s.pos+i.val]'(by omega))⟩

theorem window_eq (src : ByteArray) (ws : Words) (s : Span) (h : s.pos+s.len ≤ src.size) :
    s.bytes (emit src ws) = assignedWindow src ws s h := by
  apply ByteArray.ext_getElem
  · rw [Span.bytes,ByteArray.size_extract,emit_size,Nat.min_eq_left h,Nat.add_sub_cancel_left]
    exact Array.size_ofFn.symm
  · intro i hi hj
    change _ = (assignedWindow src ws s h).data[i]'hj
    simp only [assignedWindow,Array.getElem_ofFn]
    exact (ByteArray.getElem_extract ..).trans (at_emit (by
      have sz : i<s.len := by simpa only [assignedWindow,ByteArray.size,Array.size_ofFn] using hj
      omega))
end ModeVersions
