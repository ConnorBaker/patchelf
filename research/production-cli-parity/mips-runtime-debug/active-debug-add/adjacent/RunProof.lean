import Joined
open Patchelf.Elf.ClassView.DebugCapacityProof
def main (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    match capacitySource src with
    | .ok p =>
      IO.FS.writeBinFile (arg++".cert") p.out
      IO.println s!"{arg}: {p.rows.size} original entries, emitted size {p.out.size}"
    | .error why => IO.println s!"{arg}: refused: {why}"
