import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView

def hull (layers : List LoadPages) (size : Nat) (objects fields : List Span) :
    Except String (List Span) := do
  let startVA := (objects.map Span.pos).min?.getD 0
  let endVA := (objects.map fun o => o.pos+o.len).max?.getD 0
  let mut reads := []
  for span in fields do
    for layer in layers do
      let lo := layer.fileBase+(startVA-layer.fileVA.pos)-span.pos
      let hi := min span.len (layer.fileBase+min layer.fileVA.len (endVA-layer.fileVA.pos)-span.pos)
      for j in [min lo hi:hi] do
        let off := span.pos+j
        if layer.fileBase ≤ off && off < layer.fileBase+layer.fileVA.len then
          let va := layer.fileVA.pos+(off-layer.fileBase)
          if objects.any (fun r => r.pos ≤ va && va < r.pos+r.len) then
            if (← initialOffset layers size va) == some off then reads := ⟨off,1⟩ :: reads
  return reads
