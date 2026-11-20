import MovedRelocations
import SelectedPlacement
open Patchelf.Elf Patchelf.CLI VersionSupport.MovedPool Patchelf.Research.MovedRelocations
def main (args : List String) : IO Unit := do
  let file :: requests := args | throw (IO.userError "FILE REQUESTS")
  let src ← IO.FS.readBinFile file
  let .ok parsed := parse src | throw (IO.userError "parse")
  let e := parsed.elf
  let .ok v := Adapter.ofElfFile e | throw (IO.userError "adapter")
  if dyn : v.dynamic.isSome then
    for request in requests do
      let text ← IO.FS.readBinFile request
      let edited := Adapter.toElfFile e (replacePathBytes src e v false text dyn none)
      let shared := selected none src e edited
      let _ ← IO.ofExcept (certify src (planned none src e edited shared))
      IO.println s!"{request} shared={shared} retained"
  else throw (IO.userError "no dynamic")
