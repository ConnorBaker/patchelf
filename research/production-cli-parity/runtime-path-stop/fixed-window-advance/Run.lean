import Patchelf.Elf.PathDynamicAdvance
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let outDir :: files := args | throw <| IO.userError "supply output directory and ELF files"
  for file in files do
    let src ← IO.FS.readBinFile file
    let start ← IO.monoNanosNow
    match advanceLeadingPath src with
    | .error why => IO.println s!"{file} error {why}"
    | .ok out =>
      IO.println s!"{file} ok {(← IO.monoNanosNow)-start}"
      IO.FS.writeBinFile (System.FilePath.mk outDir / (System.FilePath.mk file).fileName.get!) out
