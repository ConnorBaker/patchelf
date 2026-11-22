import Patchelf.CLI.Flags
import Stored
import RegisteredSource
open Patchelf Elf ClassView CLI MappedPathSet
/-- Compare the original-source constructor with the actual elected class stage. -/
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let b ← IO.FS.readBinFile file
  let raw := "/original/long".toUTF8
  let some s ← IO.ofExcept (pathNameSource b) | return 3
  let consumer := FileConsumer.withReads "entry exit" RegisteredSource.bit
  let protection := (consumer.prepare b).1
  for force in [false,true] do
    let _ ← IO.ofExcept (RealStored.qualifies b raw force)
    let native := setClassPath b raw force none 4096 false
    let plain := stored b s (if force then 15 else 29) raw
    let selected := (← IO.ofExcept (PathOccurrences.evidence b raw force)).place b raw force none
      (fun p => setClassPath b raw force none (p.getD 4096) false) protection
    let realized := plain >>= fun p => cleanup b s p (protection p)
    IO.println s!"force={force} qualified=true first={repr (native.map ByteArray.size)} stored={repr (plain.map ByteArray.size)} classUsesCleanedStored={selected.toOption==realized.toOption && selected.isOk}"
  return 0
#print axioms RealStored.qualifies
