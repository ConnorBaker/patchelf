import FactorAction
open Patchelf.Elf
open MappedRequirements
def main (args : List String) : IO Unit := do
  let [base,alt,wrong] := args | throw (IO.userError "source relocated altered")
  let some s ← IO.ofExcept (elect (← IO.FS.readBinFile base)) | throw (IO.userError "not i386")
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8)]
  for name in [base,alt,wrong] do
    let bs ← IO.FS.readBinFile name
    let some t ← IO.ofExcept (elect bs) | throw (IO.userError "not i386")
    IO.println s!"source equality {s.meaning [] == t.meaning []}, action equality {s.meaning pairs == t.meaning pairs}, requested change {s.meaning pairs != s.meaning []}, check source {(checkElected (some s) bs []).isOk}"
