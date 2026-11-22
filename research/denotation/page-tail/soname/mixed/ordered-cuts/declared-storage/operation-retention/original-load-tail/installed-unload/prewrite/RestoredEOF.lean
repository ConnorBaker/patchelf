import Forecast
import Pad
import Patchelf.Elf.FileTrailer

open Patchelf Elf ClassView LoadTail

/-- Keep the typed ELF, moving its directory before the old trailing payload. -/
def main (args : List String) : IO Unit := do
  let original ← IO.FS.readBinFile args[0]!
  let requested ← IO.FS.readBinFile args[1]!
  let src ← IO.ofExcept ((parse original).mapError reprStr)
  let prepared ← IO.ofExcept ((parse requested).mapError reprStr)
  let layout := {prepared.elf with header := {prepared.elf.header with shoff := ⟨1472⟩}}
  let input := FileTrailer.split original src.elf
  let body := encodeBody layout
  let out ← IO.ofExcept (FileTrailer.restore original src.elf input body)
  let tail := original.extract input.body.size original.size
  let v ← IO.ofExcept (view original)
  let [span] := intervals v original | throw (IO.userError "expected one original LOAD tail")
  let gap := TrailerPad.minimum tail span.len
  let withGap := fun n => FileTrailer.restore original src.elf input (TrailerPad.padded body n)
  let chosen ← IO.ofExcept (withGap gap)
  let shorter ← IO.ofExcept (withGap (gap-1))
  IO.FS.writeBinFile args[4]! chosen
  IO.FS.writeBinFile args[5]! shorter
  IO.FS.writeBinFile args[2]! body
  IO.FS.writeBinFile args[3]! out
  IO.println s!"{original.size} {input.body.size} {body.size} {out.size}"
  IO.println s!"qualifies {← IO.ofExcept (ZeroForecast.qualifies original layout)}"
  IO.println s!"gap {gap}"
  let address := span.pos+span.len-1
  for mode in [ProgramTableUse.linuxMain, .glibcOpened] do
    let (_, ls, _) ← IO.ofExcept (world original mode 4096)
    let planned ← IO.ofExcept (ZeroForecast.plannedWorld layout mode)
    let encoded ← IO.ofExcept (world body mode 4096)
    let emitted ← IO.ofExcept (world out mode 4096)
    let fields := fun (p : LoadPages) => (p.fileVA,p.fileBase,p.zeroVA,p.readable,p.hasFile)
    let key := fun (w : View × List LoadPages × Nat) => (w.1,w.2.1.map fields,w.2.2)
    IO.println s!"same views/layers/origins {key planned == key encoded && key encoded == key emitted}"
    let orig ← IO.ofExcept (point original ls address)
    let pred ← IO.ofExcept (ZeroForecast.planPoint layout planned.2.1 address)
    let raw ← IO.ofExcept (point body encoded.2.1 address)
    let fresh ← IO.ofExcept (point out emitted.2.1 address)
    let corrected ← IO.ofExcept (world chosen mode 4096)
    unless key corrected == key emitted do throw (IO.userError "padded proposal changed activation")
    unless ← IO.ofExcept (agrees original chosen mode 4096) do throw (IO.userError "changed original span")
    let fixed ← IO.ofExcept (point chosen corrected.2.1 address)
    IO.println s!"{orig} {pred} {raw} {fresh} {fixed}"
