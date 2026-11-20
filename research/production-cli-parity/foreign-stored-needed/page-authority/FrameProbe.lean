import Patchelf.Elf.StoredNeeded

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  for name in args do
    let bytes ← IO.FS.readBinFile name
    match (StoredNeeded.noRuntimeCache bytes.size).run bytes with
    | .ok (_,frame) =>
      for s in frame do IO.println s!"{s.pos} {s.len}"
    | .error msg => IO.println msg
