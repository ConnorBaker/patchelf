import DeclaredRoster
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main : IO Unit := do
  let src ← IO.FS.readBinFile "z-zero"
  let raw := "$ORIGIN/../lib".toUTF8
  let q ← IO.ofExcept (acquire src raw true)
  let out ← IO.ofExcept (Single.moveRawPool src q.s raw true)
  IO.FS.writeBinFile "z-zero.reference" out
  match q.declaredRosters with
  | .ok _ => throw (IO.userError "expected full symbol-row guard to refuse")
  | .error why => IO.println s!"structural qualifier refused {why}"
