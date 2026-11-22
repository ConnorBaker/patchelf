import Geo
open Patchelf.Elf

def message : Except ValidateFailure Unit → String
  | .ok _ => "ok"
  | .error e => reprStr e

def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    for (key, old, new) in [
      ("default", validateBytes bs, Geometry.validateBytes bs),
      ("4/4", validateBytesAtPools bs 4 4, Geometry.validateBytesAtPools bs 4 4),
      ("4/17", validateBytesAtPools bs 4 17, Geometry.validateBytesAtPools bs 4 17),
      ("3/17", validateBytesAtPools bs 3 17, Geometry.validateBytesAtPools bs 3 17),
      ("4/100", validateBytesAtPools bs 4 100, Geometry.validateBytesAtPools bs 4 100)] do
      unless message old == message new do throw <| IO.userError s!"different results for {file}/{key}"
      IO.println s!"{file}\t{key}\t{message old}"
