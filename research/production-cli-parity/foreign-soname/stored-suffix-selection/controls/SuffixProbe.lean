import ForeignObserve
open Patchelf.Elf ClassView Patchelf.Research.SonameVerdef

def main (args : List String) : IO Unit := do
  for path in args do
    let file ← IO.FS.readBinFile path
    let .ok p := pick file | throw (IO.userError path)
    let base := p.linked.names[0]!
    IO.println s!"{path} {p.area.strings.pos} {p.area.strings.len} {p.runtimePool.pos} {p.poolVA} {p.index} {(String.fromUTF8? p.name).getD "?"} {p.linked.names.size} {base.1} {(String.fromUTF8? base.2).getD "?"}"
