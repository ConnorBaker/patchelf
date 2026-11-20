import Patchelf.CLI.PathOccurrences
open Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source,ordinary,request] := args | throw (IO.userError "source ordinary request")
  let src ← IO.FS.readBinFile source
  let poison ← IO.FS.readBinFile ordinary
  let raw := request.toUTF8
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  match PathOccurrences.repairVersion src s raw false poison with
  | .error why => IO.println s!"version recovery error: {why}"
  | .ok bytes =>
    match MappedPathSet.check src s raw false bytes with
    | .ok _ => IO.println "recovery supplied an accepted output"
    | .error why => IO.println s!"version recovery changed the candidate, second check error: {why}"
