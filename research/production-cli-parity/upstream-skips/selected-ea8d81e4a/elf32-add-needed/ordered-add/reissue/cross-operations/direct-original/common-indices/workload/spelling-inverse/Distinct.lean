import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd
def main (args : List String) : IO Unit := do
  let [file,target] := args | throw (IO.userError "source expected")
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw (IO.userError "missing fixed cursor")
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,"bar.so".toUTF8)]
  let roles ← IO.ofExcept (dependencyReadings src q)
  let goals := roles.map edit.apply
  unless goals.all (fun ns => ns.eraseDups == ns) do throw (IO.userError "duplicated requested spelling")
  let actual ← IO.ofExcept (dependencySlots src q edit)
  unless actual == (← IO.FS.readBinFile target) do throw (IO.userError "suffix result differs")
  IO.println s!"role lengths: {goals.map List.length}, every requested list pairwise distinct"
