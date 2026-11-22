import Patchelf.CLI.Flags
open Patchelf.Elf
def main (argv : List String) : IO Unit := do
  for x in argv do
    let b ← IO.FS.readBinFile x
    let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
    let p := FileTrailer.split b e
    let holes := p.holes.filter (FileTrailer.hasData b)
    IO.println s!"{x}: suffix={b.size - p.body.size}, holes={holes.map (fun r => (r.start,r.stop))}"
