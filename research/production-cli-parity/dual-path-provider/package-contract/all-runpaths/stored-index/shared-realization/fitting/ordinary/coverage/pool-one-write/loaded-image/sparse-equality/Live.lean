import Collector
import Canonical
import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView
open ObjectBlocks

private def nativeBlocks (src : ByteArray) : Payload := Id.run do
  let mut m : Std.ExtHashMap Nat ByteArray := ∅
  for k in [:(src.size+4095)/4096] do
    let b := src.extract (4096*k) (4096*(k+1))
    if b.data.any (· != 0) then m := m.insert k b
  return (src.size,m)

def main (args : List String) : IO Unit := do
  for input in args do
    let file ← IO.FS.readBinFile (input++".so")
    let native ← IO.FS.readBinFile (input++".payload")
    let expected := nativeBlocks native
    let sparse := ObjectSparse.fromDense native
    let some src ← IO.ofExcept (pathNameSource file) | throw (IO.userError "no mapped roles")
    let locs ← IO.ofExcept (objectLocations src.view file)
    let objects := locs.filter (fun o => o.memory.pos == 0x20000 && o.memory.len == native.size)
    unless objects.length == 2 do throw (IO.userError "expected linked and declared package_zero")
    let mut admitted := 0
    for (_,rs) in src.worlds do
      for r in rs do
        for o in objects do
          let actual ← IO.ofExcept (collect src.view file r.layers o.memory)
          unless expected == (o.memory.len,actual.val) do throw (IO.userError "native payload differs")
          admitted := admitted+1
    IO.println s!"{input} length={native.size} nonzero={sparse.2.size} blocks={expected.2.size} equal={admitted}"
