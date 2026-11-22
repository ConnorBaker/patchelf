module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf.Elf.StoredNeeded
namespace TailFrame

/-- Effective file value from the proposed assignments, before any write. -/
def byteAt (b : ByteArray) (ws : Words) (i : Nat) :=
  if i < b.size then (assigned ws i).orElse (fun _ => b[i]?) else none

theorem byteAt_emit (b : ByteArray) (ws : Words) (i : Nat) :
    (emit b ws)[i]? = byteAt b ws i := by
  by_cases hi : i<b.size
  · rw [getElem?_pos (emit b ws) i (by simpa using hi), at_emit hi]
    simp only [byteAt,if_pos hi,getElem?_pos b i hi]
    cases assigned ws i <;> rfl
  · simp [byteAt,hi]

end TailFrame
