import VersionQualification
open Patchelf.Elf Patchelf.Elf.ClassView SourceRole

def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    let some ls := v.i386Pages bs | throw (IO.userError "missing i386 pages")
    let roles ← IO.ofExcept (v.i386ProgramRoles bs ls)
    for origin in roles do
      let q ← IO.ofExcept (qualifyAt v bs ls origin)
      IO.println s!"file={file} origin={origin} exportBound={q.bound} symbols={q.count} names={q.table.names.size} indices={q.table.indices.data}"

#print axioms qualifyAt
