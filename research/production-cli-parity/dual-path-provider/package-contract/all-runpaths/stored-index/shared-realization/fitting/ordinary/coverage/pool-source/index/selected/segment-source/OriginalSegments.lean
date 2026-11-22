import Patchelf.CLI.Flags
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  for p in args do
    let a ← IO.FS.readBinFile p
    let pe ← IO.ofExcept ((parse a).mapError reprStr)
    let e := pe.elf
    let result := (CLI.moveOrdinaryPool a e "$ORIGIN/../lib".toUTF8 false).map ByteArray.size
    IO.println s!"{System.FilePath.fileName p} interp={decide e.ptInterpAgreement} dynamic={decide e.ptDynamicAgreement} congruent={decide e.segmentCongruence} ordinary={repr result}"
