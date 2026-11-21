import FlagGate
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [path,output] := args | throw (IO.userError "FILE OUTPUT")
  let src ← IO.FS.readBinFile path
  let raw := "$ORIGIN/../lib".toUTF8
  let pe ← IO.ofExcept ((parse src).mapError (fun err => (ValidateFailure.parseFailed err).message))
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original")
  let qualified ← IO.ofExcept (Staged.atFlags src raw)
  let full ← IO.ofExcept (CLI.moveOrdinaryPool src pe.elf raw)
  let remaining ← IO.ofExcept (Staged.remaining src pe.elf raw before qualified.val)
  unless full==remaining do throw (IO.userError "normal move differs from certified residual")
  IO.FS.writeBinFile output full
  IO.println s!"normal forced move reached cleanup, complete residual matched {full.size} bytes"
