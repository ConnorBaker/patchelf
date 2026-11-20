import Patchelf.CLI.PathOccurrences
open Patchelf.Elf.ClassView

def readTags (src : ByteArray) : Except String (List Nat) := do
  let v ← view src
  let f := v.format
  let mut tags := []
  for (_, layers, origins) in ← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both do
    for origin in origins do
      let row := fun i => f.field src f.program (origin+i*f.program.size)
      let i ← uniqueIndex (Array.range v.segments.size) (fun i => row i .kind == 2) "DYNAMIC"
      let tag ← v.runtimeBytes (some layers) src (row i .address) 8
      tags := (f.read tag 0 8) :: tags
  return tags

def main (args : List String) : IO Unit := do
  for p in args do
    let src ← IO.FS.readBinFile p
    IO.println s!"{repr (readTags src)} / {repr (separateDebugPath src)}"
