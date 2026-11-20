import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf.ClassView
open Patchelf.Elf.ClassView.StoredRunpath Patchelf.Elf.StoredNeeded
private def compareRows (src : ByteArray) := do
  let ((v,p,_),_) ← (tables src.size).run src
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let span : Span := ⟨p i .offset,p i .fileSize⟩
  return (PrintPath.read src, (v.activeRuntimeRows src (p i .address) span.len).map Array.size,
    (v.format.rows src span).map Array.size,(v.format.rows src span false).map Array.size)
def main (files : List String) : IO Unit := do
  for path in files do
    IO.println s!"{path} {(repr (compareRows (← IO.FS.readBinFile path))).pretty 20000}"
