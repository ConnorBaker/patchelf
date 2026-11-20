import Patchelf.Elf.ClassCacheNotes

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  for name in args do
    let bytes ← IO.FS.readBinFile name
    match (ClassView.view bytes >>= (·.runtimeCacheNotes bytes)) with
    | .error why => IO.println s!"{name} ERROR {why}"
    | .ok notes =>
      IO.println s!"{name} COUNT {notes.length}"
      for n in notes do
        let d := n.descriptor.bytes bytes
        let valid := d.size ≥ 2 && d[d.size-2]? == some 0 && d[d.size-1]? == some 0
        IO.println s!"{n.segment} {n.area.pos} {n.area.len} {n.record.pos} {n.record.len} {n.descriptor.pos} {n.descriptor.len} {valid}"
