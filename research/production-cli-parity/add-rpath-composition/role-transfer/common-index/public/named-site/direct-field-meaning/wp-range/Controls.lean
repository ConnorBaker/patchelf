import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
deriving instance BEq for Except
private def v : View := ⟨⟨true,false⟩, 3, 0, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, #[], #[]⟩
private def layer (n : Nat) : LoadPages := ⟨⟨4096,n⟩,0,⟨0,0⟩,true,true⟩
def main : IO Unit := do
  let src := (ByteArray.mk (Array.replicate 48 0)).set! 0 29 |>.set! 8 54 |>.set! 24 99 |>.set! 32 17
  let rows : Array (Nat × Nat) := #[(29,54)]
  let stop := v.activeRuntimeRows src 4096 48 (some [layer 32])
  let miss := v.activeRuntimeRows src 4096 48 (some [layer 16])
  let post := v.runtimeBytes (some [layer 32]) src 4128 16
  let missing := "inaccessible i386 relocation memory"
  let dense := v.format.rows src ⟨0,48⟩
  let noNull := v.activeRuntimeRows (src.set! 16 1) 4096 48 (some [layer 32])
  let empty := v.activeRuntimeRows (src.set! 0 0) 4096 48 (some [layer 16])
  let ragged := v.activeRuntimeRows src 4096 47 (some [layer 32])
  let badExtent := v.format.rows src ⟨0,47⟩
  let exhausted := v.format.rows (src.set! 16 1) ⟨0,48⟩
  let permissive := v.format.rows (src.set! 16 1) ⟨0,47⟩ false
  unless ragged == .ok rows && badExtent == .error "invalid dynamic extent" &&
      exhausted == .error "unterminated dynamic table" && permissive == .ok #[(29,54),(1,99)] do
    throw (IO.userError "different complete-record and termination policies")
  unless dense == .ok rows && stop == .ok rows && miss == .error missing && post == .error missing &&
      noNull == .error missing && empty == .ok #[] do throw (IO.userError "mismatch")
  IO.println (repr (dense,stop,miss,post,noNull,empty,ragged,badExtent,exhausted,permissive))
