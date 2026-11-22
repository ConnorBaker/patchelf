import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (paths : List String) : IO Unit := do
 let b ← IO.FS.readBinFile paths[0]!
 let t ← IO.FS.readBinFile paths[1]!
 let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing roles")
 IO.println (repr (checkTypedAddition b s [] t))
