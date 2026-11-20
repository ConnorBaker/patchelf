import Patchelf.Elf.NeededSpelling
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement

def main (args : List String) : IO Unit := do
  let request :: files := args | throw (IO.userError "provide the replacement name and source files")
  for p in files do
    let source ← IO.FS.readBinFile p
    let v ← IO.ofExcept (ClassView.view source)
    let roles ← IO.ofExcept (MappedVersym.lookupRoles v source)
    let counts := roles.map fun r => (r.names.size, r.version.isSome)
    match spellingMaterials source "old.so".toUTF8 request.toUTF8 with
    | .ok (_, writes, reads) =>
      IO.println s!"{(System.FilePath.mk p).fileName.getD p} {request} {counts} writes={writes.length} reads={reads.length} licensed={decide (Licensed source writes reads)}"
    | .error why => IO.println s!"{(System.FilePath.mk p).fileName.getD p} {request} {counts} {why}"
