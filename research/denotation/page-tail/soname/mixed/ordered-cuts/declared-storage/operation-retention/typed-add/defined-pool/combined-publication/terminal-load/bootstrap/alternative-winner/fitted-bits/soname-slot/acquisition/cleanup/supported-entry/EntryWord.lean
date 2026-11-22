import Patchelf.CLI.Flags
import Recorded
open Patchelf Elf ClassView CLI EntryObservation
/-- Enroll the first instruction in the standard Linux main process. -/
def main (args : List String) : IO UInt32 := do
  let read := fun (b : ByteArray) => do
    let v ← view b
    let (ls,_) ← InitialLoadTail.activation v b .linuxMain
    readWithOrigin v ls b (v.format.field b v.format.header 0 .entry) 4
  runFlags args false (fun _ => [FileConsumer.withReads "entry instruction" read])
