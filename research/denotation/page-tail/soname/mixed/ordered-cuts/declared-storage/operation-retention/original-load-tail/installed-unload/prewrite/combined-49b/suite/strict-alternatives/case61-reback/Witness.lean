import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
namespace OldPathBacking

/-- A changed byte in the old file spelling and an equal old virtual byte
    cannot share that output backing. This constrains the particular witness
    of erasure, without requiring every byte of the spelling to move. -/
theorem changed_origin {out : ByteArray} (v : UInt8) (i x : Nat) (ls : List LoadPages)
    (changed : (out[i]?).getD 0 ≠ v)
    (preserved : (do let off ← initialOffset ls out.size x
                     pure ((off.bind (out[·]?)).getD 0)) = .ok v) :
    initialOffset ls out.size x ≠ .ok (some i) := by
  intro same
  rw [same] at preserved
  exact changed (Except.ok.inj preserved)
end OldPathBacking
