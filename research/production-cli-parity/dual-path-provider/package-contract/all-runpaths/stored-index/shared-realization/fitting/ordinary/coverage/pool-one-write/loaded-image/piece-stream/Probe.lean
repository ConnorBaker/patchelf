import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readBinFile args[0]!
  let some source ← IO.ofExcept (pathNameSource input) | throw (IO.userError "missing source")
  let before ← IO.ofExcept (initialObjectsAt input source)
  for f in args.drop 1 do
    let out ← IO.FS.readBinFile f
    let some target ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing target")
    let current ← IO.ofExcept (initialObjectsAt out target)
    let retained := retainObjectValues input out before current
    let direct := PathVersionPlacement.retainedInitial before out target
    let checked := check input source "$ORIGIN/lib".toUTF8 true out
    IO.println s!"{f} retained={repr retained} direct={repr direct} check={repr checked.isOk}"
