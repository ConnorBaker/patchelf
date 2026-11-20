import Patchelf.Elf.MappedVersym
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  for s in args do
    let bs ← IO.FS.readBinFile s
    let v ← IO.ofExcept (view bs)
    let some layers := v.i386Pages bs | throw (IO.userError "missing i386 map")
    let origins ← IO.ofExcept (v.i386ProgramRoles bs layers)
    let rs ← IO.ofExcept (MappedVersym.roles v bs)
    for (origin,t) in origins.zip rs do
      let some t := t | throw (IO.userError "missing version table")
      let addr := v.format.read bs t.pointer.pos 4
      IO.println s!"origin={origin} VERSYM={addr} observedSymbols={t.names.size} observedVersym={t.indices.data}"
