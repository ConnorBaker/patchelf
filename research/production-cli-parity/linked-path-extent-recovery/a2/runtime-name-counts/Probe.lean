import Patchelf.Elf.RuntimeNameCounts
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    for (page,layers,origins) in (← IO.ofExcept (phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both)) do
      for off in origins.eraseDups do
        let (_,rows) ← IO.ofExcept (v.mappedDynamic bs layers off)
        let counts ← IO.ofExcept (v.runtimeNameCounts64 bs layers rows)
        IO.println s!"{file} {page} {off} {repr counts}"
