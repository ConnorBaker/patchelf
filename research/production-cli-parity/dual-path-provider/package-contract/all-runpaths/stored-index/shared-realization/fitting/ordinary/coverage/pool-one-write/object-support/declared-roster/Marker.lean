import JoinedObjects
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  for input in args do
    let src ← IO.FS.readBinFile input
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
    let locs ← IO.ofExcept (pathObjects src s)
    let marked := structuredObjects src s
    IO.println s!"{input} structured {marked} declared (25,184) {(locs.any (fun o => o.table==25 && o.symbol==184))}"
