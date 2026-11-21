import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    let v ← IO.ofExcept (view src)
    let row := fun i => v.format.field src v.format.program (v.phBase i)
    let worlds := fun use => (phtWorlds v row use).map (List.map (fun (p,ls,origins) => (p,ls.length,origins)))
    let name := v.kernelInterpreter src
    let mapped := interpreterWorldValues v src fun ls va => do
      let n ← name
      let b ← v.runtimeBytes (some ls) src va (n.size+1)
      pure (b == n.push 0)
    IO.println (repr (arg,worlds .linuxMain,worlds .glibcOpened,worlds .both,mapped))
