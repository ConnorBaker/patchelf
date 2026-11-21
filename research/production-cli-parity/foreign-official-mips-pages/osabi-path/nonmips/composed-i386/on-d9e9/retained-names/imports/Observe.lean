import Patchelf.CLI.Flags
open Patchelf.CLI Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected input")
  let src ← IO.FS.readBinFile file
  let old ← IO.ofExcept (i386Imports src)
  let staged ← IO.ofExcept <| setClassOsAbi (← IO.ofExcept (ClassView.view src)) src 3
  let changed ← IO.ofExcept (i386Imports staged)
  IO.println (repr (old.map fun role => role.map fun use => (use.1,use.2.1,use.2.2.1)))
  IO.println (repr (old == changed))
