import Patchelf.CLI.Maps
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [file, typed, cls] := args | throw (IO.userError "expected three paths")
  let src ← IO.FS.readBinFile file
  let .ok pe := parse src | throw (IO.userError "typed parse refused")
  let v ← IO.ofExcept (ClassView.view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let ws ← IO.ofExcept (ClassView.DynamicRows.assignments src v.format ⟨dyn.file,rows⟩)
  let .ok (.bytes out) := compactDynamicRows src pe.elf (pure ·.isRpathish) |
    throw (IO.userError "expected typed edit")
  IO.FS.writeBinFile typed out
  IO.FS.writeBinFile cls (StoredNeeded.emit src ws)
