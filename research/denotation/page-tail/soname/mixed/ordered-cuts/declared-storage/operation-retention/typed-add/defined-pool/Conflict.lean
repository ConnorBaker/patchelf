import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView

def firstConflict (src target : ByteArray) : Except String (List (Nat × Nat × Nat × Nat × List Nat)) := do
  let d ← InitialLoadTail.fromImage src
  let v ← view target
  let mut changed := []
  for (mode,reads) in d do
    let (ls,_) ← InitialLoadTail.activation v target mode
    for (span,wanted) in reads do
      for j in [:span.len] do
        let before := ((wanted.2.get? (j/4096)).bind (·[j%4096]?)).getD 0
        let some off ← initialOffset ls target.size (span.pos+j) | continue
        let some after := target[off]? | continue
        if before != after then
          let owners := v.sections.toList.zipIdx.filterMap fun (sec,i) =>
            if sec.kind != 8 && sec.file.pos ≤ off && off < sec.file.pos+sec.file.len then some i else none
          changed := (span.pos+j,off,before.toNat,after.toNat,owners)::changed
          break
  return changed.reverse

def main (args : List String) : IO Unit := do
  let [a,b] := args | return
  IO.println (repr (← IO.ofExcept <| firstConflict (← IO.FS.readBinFile a) (← IO.FS.readBinFile b)))
