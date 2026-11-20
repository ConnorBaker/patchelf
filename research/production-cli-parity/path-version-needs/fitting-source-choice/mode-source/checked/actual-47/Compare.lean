import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let srcFile :: dstFile :: reqFile :: offsets := args | throw (IO.userError "src dst request offsets")
  let src ← IO.FS.readBinFile srcFile
  let out ← IO.FS.readBinFile dstFile
  let req ← IO.FS.readBinFile reqFile
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  for off in none :: offsets.map String.toNat? do
    let bytes := match off with | none => out | some n => out.set! n (out[n]! ^^^ 1)
    match PathOccurrences.check src source req false bytes with
    | .ok _ => IO.println s!"{off} ok"
    | .error e => IO.println s!"{off} {e}"
