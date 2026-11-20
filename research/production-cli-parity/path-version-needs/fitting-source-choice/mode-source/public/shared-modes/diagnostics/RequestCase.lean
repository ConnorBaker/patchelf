import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  let mode :: text :: dest :: file :: [] := args | throw (IO.userError "MODE TEXT DEST FILE")
  let src ← IO.FS.readBinFile file
  match originalCommand src text dest file (mode == "forced") with
  | .error why => IO.println (repr ("declined",why))
  | .ok ⟨plan,_⟩ =>
    IO.FS.writeBinFile dest (StoredNeeded.emit src plan.plan.words)
    IO.println (repr ("qualified",plan.plan.words.length))
