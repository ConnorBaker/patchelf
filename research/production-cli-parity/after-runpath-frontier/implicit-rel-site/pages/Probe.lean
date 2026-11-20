import Patchelf.Elf.ClassPlacement
open Patchelf.Elf
def main (paths : List String) : IO Unit := do
  for path in paths do
    let b ← IO.FS.readBinFile path
    let r := do
      let v ← ClassView.view b
      let site ← v.i386InitialSpan b 0x51e4
      return (site.pos,site.len,v.format.read b site.pos site.len)
    IO.println (repr r)
