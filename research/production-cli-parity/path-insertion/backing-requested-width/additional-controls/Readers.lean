import Patchelf.Elf.StoredNeeded

open Patchelf.Elf Patchelf.Elf.ClassView

def main (names : List String) : IO Unit := do
  for name in names do
    IO.println "BEGIN CASE"
    let src ← IO.FS.readBinFile name
    let v ← IO.ofExcept (view src)
    let ph := fun i => v.format.field src v.format.program (v.phBase i)
    let qs := [(2688,600),(2704,0),(2688,0),(0,0),(17148,0),(17148,1),(2^52,0),(2^52,24)]
    for (a,n) in qs do
      IO.println (repr (a,n,v.backingWith src.size ph a n))
    let needed := StoredNeeded.interpret src
    IO.println (repr (needed.map fun v => v.1.map fun x => (x.1,x.2.1.data,x.2.2.data)))
    IO.println (repr ((runtimeRelocations src).map fun (_,ts) => ts.toList.map fun (t : RelocationTable) => (t.role,t.records.size)))
