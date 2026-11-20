import ModePublication

open Patchelf.Elf OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  let [file, output] := args | throw (IO.userError "SOURCE OUTPUT")
  let src ← IO.FS.readBinFile file
  let ⟨fit, _⟩ ← IO.ofExcept (originalCommand src "$ORIGIN/providers" output file)
  IO.FS.writeBinFile output (StoredNeeded.emit src fit.plan.words)
