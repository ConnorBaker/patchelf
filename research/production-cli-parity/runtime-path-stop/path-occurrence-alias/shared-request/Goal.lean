import Patchelf.CLI.PathOccurrences

open Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [file,arg] := args | throw (IO.userError "expected FILE PATH")
  let bytes ← IO.FS.readBinFile file
  let some roles ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "no acquired role")
  IO.println s!"{roles.linked.size} linked roles"
  for r in roles.linked do
    match PathOccurrences.roleGoal bytes roles.view r true arg.toUTF8 false with
    | .ok _ => IO.println "goal succeeded"
    | .error why => IO.println why
