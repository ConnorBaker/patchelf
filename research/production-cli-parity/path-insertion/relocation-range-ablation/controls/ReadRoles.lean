import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [s, t] := args | throw (IO.userError "source and result required")
  let src ← IO.FS.readBinFile s
  let dst ← IO.FS.readBinFile t
  let (f, tables) ← IO.ofExcept (runtimeRelocations src)
  IO.println s!"wide={f.wide}, big-endian={f.msb}"
  for p in tables do
    IO.println s!"role={p.role}, kind={p.kind}, size={p.records.size}, entry={p.entrySize}, count={p.relativeCount}"
  IO.ofExcept (retainRuntimeRelocations src dst)
