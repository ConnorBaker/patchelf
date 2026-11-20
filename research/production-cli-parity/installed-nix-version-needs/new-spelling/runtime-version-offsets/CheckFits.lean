import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
 let root :: names := args | throw (IO.userError "root and files")
 for n in names do
  let a ← IO.FS.readBinFile (root++"/"++n++".so")
  let b ← IO.FS.readBinFile (root++"/"++n++"-fitted.so")
  let some s ← IO.ofExcept (pathNameSource a) | throw (IO.userError n)
  let status := match PathOccurrences.check a s "$ORIGIN/providers".toUTF8 false b with
    | .ok _ => "ok" | .error why => why
  IO.println s!"{n} {status}"
