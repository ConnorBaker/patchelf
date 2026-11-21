import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
def main : IO Unit := do
  for (src,dst,err) in [("z","new-table-aligned",""),("z","new-table-unaligned","path edit misaligns a runtime relocation table"),
      ("new-table-unaligned","z",""),("z","initial-site","")] do
    let old ← IO.FS.readBinFile src
    let new ← IO.FS.readBinFile dst
    let result := retainRuntimeRelocations old new
    match result with
    | .ok _ => unless err.isEmpty do throw (IO.userError "accepted unexpectedly")
    | .error msg => unless msg==err do throw (IO.userError msg)
    IO.println s!"{src} -> {dst}: {repr result}"
