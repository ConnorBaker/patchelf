import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "source rename")
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw (IO.userError "missing fixed cursor")
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,text.toUTF8)]
  let roles ← IO.ofExcept (dependencyReadings src q)
  let mut uncached := 0
  let mut reused := 0
  let mut counts := []
  for old in roles do
    let goal := edit.apply old
    counts := (old.length,goal.eraseDups.length)::counts
    uncached := uncached + old.length*goal.length
    reused := reused + old.length*goal.eraseDups.length
  IO.println s!"(source occurrences,distinct goals) {counts.reverse}, scan visits per pass {uncached} -> {reused}"
