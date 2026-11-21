import Patchelf.CLI.Flags
open Patchelf.Elf ClassView NeededReplacement
def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let roles ← IO.ofExcept (providerRows src (← IO.ofExcept (view src)))
    IO.println s!"{f} missing-tags={repr (roles.map (fun r => r.toList.filterMap fun (tag,name) => if name.isNone then some tag else none))}"
