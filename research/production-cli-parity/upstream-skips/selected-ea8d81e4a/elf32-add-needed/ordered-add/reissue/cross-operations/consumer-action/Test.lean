import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["before","short"] do
    let b ← IO.FS.readBinFile n
    let some q := dependencyCursor b | throw (IO.userError "missing cursor")
    IO.println s!"{n} old {repr (dependencyReadings b q)}"
    let o := n++".out"
    IO.FS.writeFile o "SENTINEL"
    let rc ← _root_.main ["--remove-needed","libfoo.so","--output",o,n]
    IO.println s!"{n} rc {rc} final {repr (dependencyReadings (← IO.FS.readBinFile o) q)}"
