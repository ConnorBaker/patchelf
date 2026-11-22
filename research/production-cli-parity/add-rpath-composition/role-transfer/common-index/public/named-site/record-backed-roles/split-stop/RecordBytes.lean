import Dense
import ScalarRole
open Patchelf Elf ClassView StoredNeeded StoredMeaning LoadedPrototype
namespace StoredMapped

/-- Preserve the loader reader's full-width accessibility check and zero-fill for a split record. -/
def recordBytes (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (addr n : Nat) : Except String ByteArray := do
  match v.runtimeOrigin (some ls) src addr n with
  | .ok area => return PoolIndex.window src ws area
  | .error _ =>
    need (addr+n ≤ 256^v.format.word && n ≤ src.size) "unsupported i386 runtime extent"
    collect n fun i => do
      return ((← initialOffset ls src.size (addr+i)).bind (PoolIndex.byte src ws)).getD 0

theorem recordBytes_eq (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (addr n : Nat) :
    recordBytes src ws v ls addr n = v.runtimeBytes (some ls) (emit src ws) addr n := by
  rw [LoadedPrototype.same]
  simp only [recordBytes,bytes,origin_same,emit_size,PoolIndex.window_image,atByte,show PoolIndex.byte src ws = (fun i => (emit src ws)[i]?) from funext (PoolIndex.byte_image src ws)]
  rfl
end StoredMapped
