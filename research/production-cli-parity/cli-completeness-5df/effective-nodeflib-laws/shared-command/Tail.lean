import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [src,typed,placed] := args | throw (IO.userError "input and two outputs")
  let bytes ← IO.FS.readBinFile src
  let pe ← IO.ofExcept ((parse bytes).mapError reprStr)
  let out ← IO.ofExcept ((compactDynamicRows bytes pe.elf (fun r => pure (r.isRpathish))).mapError CliError.message)
  let .bytes b := out | throw (IO.userError "no change")
  IO.FS.writeBinFile typed b
  let v ← IO.ofExcept (ClassView.view bytes)
  let dyn ← IO.ofExcept (v.section bytes ".dynamic")
  let rows ← IO.ofExcept (v.format.rows bytes dyn.file)
  let words ← IO.ofExcept (ClassView.DynamicRows.assignments bytes v.format ⟨dyn.file,rows⟩ (fun r => pure (ClassView.DynamicRows.retained r)))
  IO.FS.writeBinFile placed (StoredNeeded.emit bytes words)
