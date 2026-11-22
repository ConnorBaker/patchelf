import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let stamp := fun (r : PathNameRole) => (r.layers.head?.map (fun l => l.fileVA.len),r.phtOrigin)
  let old := (s.worlds.flatMap fun w => w.2.map stamp) ++ s.linked.toList.map stamp
  let now := (← IO.ofExcept (MappedPathSet.pools src s)).map (fun p => stamp p.1)
  IO.println (reprStr old)
  IO.println (reprStr now)
  return 0
