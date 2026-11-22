import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
def observations (src out : ByteArray) : Except String (List String) := do
  let s ← view src
  let v ← view out
  let ls := (List.range s.segments.size).filterMap fun i =>
    let row := s.format.field src s.format.program (s.phBase i)
    if row .kind == 1 && row .memorySize > row .fileSize then
      some (Span.mk (row .address+row .fileSize) (row .memorySize-row .fileSize)) else none
  let mut changes := []
  for (mode,xs) in ← InitialLoadTail.acquire s src do
    let (layers,_) ← InitialLoadTail.activation v out mode
    for (area,payload) in xs do
      if (← objectPayload v out layers area) != payload then
        let kind := if ls.contains area then "load" else "dynamic"
        let name := match mode with | .linuxMain => "linux" | _ => "glibc"
        changes := s!"{name}:{kind}:{area.pos}:{area.len}" :: changes
  return changes.reverse
def main (args : List String) : IO Unit := do
  for (f,i) in args.zipIdx do
    let src ← IO.FS.readBinFile f
    for n in ["new"] do
      if !(← System.FilePath.pathExists s!"previous/{i}-{n}") then continue
      let out ← IO.FS.readBinFile s!"previous/{i}-{n}"
      IO.println s!"{i}\t{n}\t{repr (observations src out)}"
