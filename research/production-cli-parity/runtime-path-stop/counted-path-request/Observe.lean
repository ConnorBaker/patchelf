import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView

def main (args : List String) : IO UInt32 := do
  let [source, target, operand, mode] := args | return 2
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile target
  let raw ← IO.FS.readBinFile operand
  let .ok (some before) := pathNameSource src | return 3
  let .ok (some after) := pathNameSource dst | return 4
  let result := Patchelf.CLI.PathOccurrences.check src before raw (mode == "force") dst
  let symbols := before.meaning.symbols == after.meaning.symbols
  IO.println s!"check={result.isOk};symbols={symbols}"
  if result.isOk && symbols then return 0 else return 5
