import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet
def main (xs : List String) : IO Unit := do
  let [src,output] := xs | throw (IO.userError "SOURCE OUTPUT")
  let input ← IO.FS.readBinFile src
  let out ← IO.FS.readBinFile output
  let old ← IO.ofExcept (initialObjects input)
  let current ← IO.ofExcept (initialObjects out)
  IO.println s!"input-valid={(validateBytes input).isOk} output-valid={(validateBytes out).isOk}"
  IO.println s!"old-linked={repr (old.1.map fun x => (x.1,x.2.1))} new-linked={repr (current.1.map fun x => (x.1,x.2.1))}"
  IO.println s!"exact={old == current} retained={repr (retainObjectValues input out old current)}"
