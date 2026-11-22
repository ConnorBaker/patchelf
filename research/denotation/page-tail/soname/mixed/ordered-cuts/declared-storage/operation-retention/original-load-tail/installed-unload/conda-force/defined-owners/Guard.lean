import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet
def test (a b : ByteArray) : Except String String := do
  let some s ← pathNameSource a | throw "no original source"
  let some t ← pathNameSource b | throw "no final source"
  return s!"version={repr (PathVersionNeeds.check a s b t)}; retention={repr (retainChanged a b)}"
def main (xs : List String) : IO Unit := do
  for pair in xs do
    let [a,b] := pair.splitOn "=" | throw (IO.userError "expected file=file")
    IO.println s!"{pair} {← IO.ofExcept (test (← IO.FS.readBinFile a) (← IO.FS.readBinFile b))}"
