import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.Adapter
def inspect (tag : String) (e f : ElfFile) : IO Unit := do
  let diff := (e.sections.zip f.sections).zipIdx.filter fun ((a,b),_) => a.encodedSize != b.encodedSize || a.writeContent != b.writeContent
  IO.println s!"{tag} {diff.map fun ((a,b),i) => (i,a.encodedSize,b.encodedSize)}"
def main (args : List String) : IO Unit := do
  for path in args do
    let raw ← IO.FS.readBinFile path
    let e := (← IO.ofExcept ((parse raw).mapError reprStr)).elf
    let v ← IO.ofExcept ((ofElfFile e).mapError reprStr)
    inspect "str" e (applyDynstr e v.dynstr)
    inspect "symbols" e (applyDynsym e v.dynsym)
    inspect "dynamic" e (applyDynamic e v.dynamic)
    inspect "versym" e (applyVersym e v.versym)
    inspect "sysv" e (applySysvHash e v.sysvHash)
    inspect "gnu" e (applyGnuHash e v.gnuHash)
    inspect "need" e (applyVerneed e v.verneed)
    inspect "interp" e (applyInterp e v.interp)
    inspect "all" e (toElfFile e v)
