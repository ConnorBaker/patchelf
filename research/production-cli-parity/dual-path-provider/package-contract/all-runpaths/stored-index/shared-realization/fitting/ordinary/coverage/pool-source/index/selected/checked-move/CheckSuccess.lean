import SuccessfulMove
open Patchelf Elf ClassView MappedPathSet PoolSource Moved.Requested

def Moved.Requested.completeCase (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  match succeed src "$ORIGIN/../lib".toUTF8 with
  | .error why => IO.println ("declined "++why)
  | .ok ⟨r,_⟩ =>
    IO.FS.writeBinFile args[1]! r.move.clean
    IO.println s!"source qualified, ordinary move returns {r.move.clean.size} bytes"
