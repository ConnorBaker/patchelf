import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
def observations (src : ByteArray) : Except String (List String) := do
  let s ← view src
  let ls := (List.range s.segments.size).filterMap fun i =>
    let row := s.format.field src s.format.program (s.phBase i)
    if row .kind == 1 && row .memorySize > row .fileSize then
      some (Span.mk (row .address+row .fileSize) (row .memorySize-row .fileSize)) else none
  let mut changes := []
  for (mode,xs) in ← InitialLoadTail.acquire s src do
    for (area,payload) in xs do
      if true then
        let kind := if ls.contains area then "load" else "dynamic"
        let name := match mode with | .linuxMain => "linux" | _ => "glibc"
        changes := s!"{name}:{kind}:{area.pos}:{area.len}:{payload.2.size}" :: changes
  return changes.reverse

def main (args : List String) : IO Unit := do
  for (f,i) in args.zipIdx do
    IO.println s!"{i}\t{repr (observations (← IO.FS.readBinFile f))}"
