import Patchelf.CLI.Flags
open Patchelf Elf CLI

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  let p ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  unless (commandSectionNames p.elf) matches .error "section name offset out of bounds" do
    throw (IO.userError "expected decoded name-extent refusal")
  let _ ← IO.ofExcept (ClassView.view src)
  let some _ ← IO.ofExcept (ClassView.pathNameSource src) | throw (IO.userError "expected actual source roles")
