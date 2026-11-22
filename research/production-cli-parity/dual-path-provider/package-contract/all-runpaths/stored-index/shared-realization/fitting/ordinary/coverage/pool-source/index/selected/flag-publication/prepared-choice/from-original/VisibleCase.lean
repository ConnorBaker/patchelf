import VisibleForce
open Patchelf Elf CLI Moved.Publication
def main (args : List String) : IO Unit := do
  let [path,out] := args | throw (IO.userError "SOURCE DEST")
  let src ← IO.FS.readBinFile path
  let raw := "$ORIGIN/../lib".toUTF8
  match visible src raw with
  | .error why => IO.println s!"declined {why}"
  | .ok ⟨r,_⟩ =>
    IO.FS.writeBinFile out r.move.clean
    IO.println s!"flag recovery certified, adaptive={r.move.policy}, bytes={r.move.clean.size}"
