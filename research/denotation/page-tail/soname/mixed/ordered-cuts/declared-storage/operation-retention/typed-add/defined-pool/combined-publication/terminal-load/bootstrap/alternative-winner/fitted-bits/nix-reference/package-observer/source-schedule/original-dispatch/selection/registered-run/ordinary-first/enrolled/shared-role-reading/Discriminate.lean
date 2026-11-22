import Meaning
open Patchelf Elf ClassView CLI PackageSet
def main (args : List String) : IO UInt32 := do
  let [src,out] := args | return 2
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile out
  let s ← IO.ofExcept (role a)
  let t ← IO.ofExcept (role b)
  IO.println s!"same size {a.size == b.size}; same header {a.extract 0 64 == b.extract 0 64}; same role meaning {s.meaning == t.meaning}; role on changed bytes {(← IO.ofExcept (role b ((RoleReader.fresh.atFile a).atFile a))).meaning == t.meaning}"
  return 0
