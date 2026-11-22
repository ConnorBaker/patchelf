import Patchelf.Elf.ClassObjects
import Hull
open Patchelf Elf ClassView
def main : IO Unit := do
  let l : LoadPages := ⟨⟨100,4⟩,2,⟨0,0⟩,true,true⟩
  let roster : List Span := ⟨100,1⟩ :: (List.range 8191).map (fun i => ⟨200+i,1⟩)
  for tag in ["old","hull","hull","old"] do
    let f := if tag=="old" then mappedObjectReads else hull
    let t ← IO.monoNanosNow
    let mut entries := 0
    for i in [:128] do
      let rs ← IO.ofExcept (f [l] (20+i) roster [⟨2,1⟩])
      entries := entries + rs.length
    let ns ← IO.monoNanosNow
    IO.println s!"{tag} {entries} {ns-t}"
