import Apply
open Patchelf Elf ClassView CLI
/-- Use the registered VA to choose a byte of this very path template. -/
def windowChoice (va : Nat) (mask : UInt8) (key : ByteArray) : StoredAlternative := fun src _ template spans => do
  let (v,layers) ← (SourceWindow.mapped src).toOption
  let origin ← (v.runtimeOrigin (some layers) src (va-31) 63).toOption
  let i := origin.pos+31
  if h : i < template.size ∧ spans.any (fun s => s.pos ≤ i && i < s.pos+s.len) then
    let old ← src[i]?
    let byte ← SourceWindow.preferred template key ⟨i,h.1⟩ old mask
    return some (⟨⟨i,h.1⟩,h.2⟩,byte)
  else none

