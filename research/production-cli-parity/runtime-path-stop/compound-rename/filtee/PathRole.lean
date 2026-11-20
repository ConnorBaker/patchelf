import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source, target] := args | throw <| IO.userError "two files"
  let some old ← IO.ofExcept (pathNameRoles (← IO.FS.readBinFile source)) | throw <| IO.userError "no source"
  let some fresh ← IO.ofExcept (pathNameRoles (← IO.FS.readBinFile target)) | throw <| IO.userError "no output"
  let paths (r : PathStrings) := r.filter fun p => p.1 == 15 || p.1 == 29
  let expected := #[(29, some "$ORIGIN".toUTF8)]
  let goal := fresh.linked.all (fun r => paths r == expected) &&
    fresh.worlds.all (fun (_, roles) => roles.all (fun r => paths r == expected))
  IO.println (old.withoutPaths == fresh.withoutPaths, goal)
