import Patchelf.Elf.Parser
import Patchelf.Elf.Encoder

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let .ok file := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "parse")
  let mask := some (file.elf.sections.mapIdx fun i _ => file.elf.dynstrIdx == some i)
  let e := growEOFWith none file.elf mask true
  let start ← IO.monoMsNow
  let mut total := 0
  for i in [:24] do
    let bytes := encodeBody {e with header := {e.header with entry := ⟨e.header.entry.val+i⟩}}
    total := total + (Reader.readU8 bytes 24).toNat
  IO.println s!"{(← IO.monoMsNow) - start} {total}"
