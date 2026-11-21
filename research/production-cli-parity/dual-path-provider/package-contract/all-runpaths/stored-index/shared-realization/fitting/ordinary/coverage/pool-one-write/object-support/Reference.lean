import RosterJoin
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected input")
  let src ← IO.FS.readBinFile name
  let raw := "$ORIGIN/../lib".toUTF8
  let q ← IO.ofExcept (acquire src raw true)
  let out ← IO.ofExcept (Single.moveRawPool src q.s raw true)
  IO.FS.writeBinFile (name++".reference") out
  let ⟨_⟩ ← IO.ofExcept (withRuntimeRosters q)
  IO.println s!"runtime roster table frame admitted at all {q.s.worlds.length} worlds"
