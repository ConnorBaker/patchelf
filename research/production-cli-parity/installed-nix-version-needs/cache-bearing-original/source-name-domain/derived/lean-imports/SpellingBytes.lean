import ProjectedSpellingPool
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView
namespace Patchelf.Research.ForceRole
/-- Source bytes or the first covering assignment must supply every character and its terminator. -/
def Spelling (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) (value : ByteArray) : Prop :=
  i + value.size + 1 ≤ pool.len ∧ (StringTable.findNullFrom value 0 0).getD value = value ∧
  ∀ k : Fin (value.push 0).size,
    (assigned ws (pool.pos + (i + k.val))).getD (src[pool.pos + (i + k.val)]?.getD 0) = (value.push 0)[k]

theorem Spelling.lookup (h : Spelling src ws pool i value) :
    (StringTable.mk (poolCells src ws pool)).lookup i = some value := by
  obtain ⟨inside,clean,cells⟩ := h
  rw [←clean]
  apply StringTable.lookup_of_stored_bytes
  apply ByteArray.ext_getElem
  · have len : (poolCells src ws pool).size=pool.len := Array.size_ofFn
    rw [ByteArray.size_extract,len,Nat.min_eq_left inside,ByteArray.size_push]
    omega
  · intro k hk hv
    simpa [poolCells,ByteArray.getElem_extract,ByteArray.getElem_eq_getElem_data,
      Array.getElem_ofFn] using cells ⟨k,hv⟩

end Patchelf.Research.ForceRole
