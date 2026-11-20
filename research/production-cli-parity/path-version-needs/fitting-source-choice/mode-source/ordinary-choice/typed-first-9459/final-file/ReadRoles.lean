import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf ClassView

def tags (r : PathNameRole) : List Nat :=
  (r.strings.toList.map Prod.fst).filter fun t => t == 15 || t == 29

def roles (bytes : ByteArray) : Except String (Array (List Nat) × List (Nat × List (List Nat))) := do
  let some src ← pathNameSource bytes | throw "missing roles"
  return (src.linked.map tags, src.worlds.map fun w => (w.1,w.2.map tags))

def main (args : List String) : IO Unit := do
  for f in args do
    IO.println (repr (f,roles (← IO.FS.readBinFile f)))
