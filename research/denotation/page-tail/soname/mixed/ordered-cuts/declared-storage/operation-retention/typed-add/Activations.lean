import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for name in args do
    let b ← IO.FS.readBinFile name
    let v ← IO.ofExcept (view b)
    let origins := fun mode => (InitialLoadTail.activation v b mode).map Prod.snd
    let ranges := (InitialLoadTail.acquire v b).map fun frames => frames.map fun (_,reads) => reads.map Prod.fst
    IO.println (repr (v.pht.pos,origins .linuxMain,origins .glibcOpened,ranges))
