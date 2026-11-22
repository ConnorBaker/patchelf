import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView

deriving instance Repr for LoadPages
deriving instance Repr for PathNameRole
deriving instance Repr for PathNameSource

def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    let row := fun i => v.format.field bs v.format.program (v.phBase i)
    for (label,use) in [("linux",ProgramTableUse.linuxMain),("glibc",.glibcOpened),("both",.both)] do
      for common in [false,true] do
        IO.println (reprStr (phtWorlds v row use loadPages common))
      let worlds := activeWorlds v row use
      let roleResult := pathNameSourceFor use bs
      IO.println (reprStr worlds)
      IO.println (reprStr roleResult)
      IO.eprintln s!"{file} {label} active={repr (worlds.map fun ws => ws.map fun (p,rs) => (p,rs.length))} roles={repr (roleResult.map fun found => found.map fun src => src.worlds.map fun (p,rs) => (p,rs.length))}"
