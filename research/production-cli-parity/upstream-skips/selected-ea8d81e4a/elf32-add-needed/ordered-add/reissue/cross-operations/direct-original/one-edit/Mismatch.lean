import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI OrderedAdd
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected file")
  let src ← IO.FS.readBinFile input
  let some q := dependencyCursor src | throw (IO.userError "missing cursor")
  let a : FlagArgs := { values := [("--remove-needed", .inr "libfoo.so".toUTF8)] }
  let mismatch := DependencyEdit.request [] [] []
  let actual := DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed") a.replacements
  for (label,e) in [("mismatched",mismatch),("actual",actual)] do
    IO.println s!"{label}: {repr (checkDependencyRequest src src q a e)}"
