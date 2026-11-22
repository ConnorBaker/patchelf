import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def probe (src raw : ByteArray) := do
  let some source ← pathNameSource src | throw "absent"
  let demand ← InitialLoadTail.acquire source.view src
  let size := demand.map fun (r : ProgramTableUse × List (Span × ObjectPayload)) => r.2.map fun (p : Span × ObjectPayload) => (p.1.len,p.2.2.size)
  let first := InitialLoadTail.retain demand (← view raw) raw
  let result := (InitialLoadTail.place demand raw).map fun placed => (placed==raw, placed==src)
  let a : FlagArgs := {values := [("--add-needed",.inr "$ORIGIN/../lib/long-directory-name".toUTF8)]}
  let checked := (flagBytes a {} src raw).map fun out => (out==raw, out==src)
  return (size, first, result, checked)

def main (args : List String) : IO Unit := do
  let src :: xs := args | throw (IO.userError "source proposals")
  let b ← IO.FS.readBinFile src
  for x in xs do
    let proposal ← IO.FS.readBinFile x
    IO.println s!"{x}: {repr (probe b proposal)}"
