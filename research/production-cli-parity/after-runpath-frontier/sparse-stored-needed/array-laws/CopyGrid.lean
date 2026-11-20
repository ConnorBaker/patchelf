import NeededWords
open Patchelf.Elf.ClassView Patchelf.Research.NeededFootprint

private def bytes (start count : Nat) : ByteArray :=
  ⟨Array.ofFn (n := count) (fun i => (start+i.val).toUInt8)⟩

def main : IO Unit := do
  let mut checked := 0
  for size in [:8] do
    let src := bytes 0 size
    for a in [:10] do
      for b in [:10] do
        for len in [:7] do
          for m in [:7] do
            let ws : Words := [(⟨a, 99⟩, bytes 90 len), (⟨b, 0⟩, bytes 200 m)]
            unless emit src ws == reference src ws do
              throw (IO.userError s!"mismatch at {(size,a,b,len,m)}")
            checked := checked+1
  IO.println checked
