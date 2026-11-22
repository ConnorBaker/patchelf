import FitWire
import Operand
open Patchelf Elf ClassView StoredNeeded CLI
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    for force in [false,true] do
      let test := do
        let r ← LicensedFitting.original b "x".toUTF8 (if file.endsWith "first-src" then [] else site b 0) (if force then 15 else 29)
        let _ ← LicensedFitting.wire (force := force) r
        return r.slot.stop
      IO.println s!"{file} force={force} {reprStr test}"
