import Patchelf.CLI.PathOccurrences
open Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [source, path, target] := args | throw (IO.userError "expected source, request, output")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "unknown source")
  let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "unknown output")
  let result := PathOccurrences.check src s path.toUTF8 false out
  IO.println s!"before={s.worlds.map Prod.fst}; after={t.worlds.map Prod.fst}; accepted={result.isOk}"
