import Recorded
import Patchelf.CLI.Flags
open Patchelf CLI Elf ClassView EntryObservation
def main (args : List String) : IO UInt32 := do
  let profile :: file :: arguments := args | throw (IO.userError "profile file argv")
  let arguments := arguments.map fun arg =>
    if arg == "{counted}" then "/original/long" ++ String.singleton (Char.ofNat 0) ++ "Z" else arg
  let reader := fun b => do
    let ((bit,_,value),reads) ← recorded b
    let value := if profile == "byte" then value else (value >>> bit) &&& 1
    let kept := match profile with
      | "empty" => []
      | "wrong" => [Span.mk 329 1]
      | _ => reads
    return (value,kept)
  if profile == "inspect" then
    IO.println s!"{repr (← IO.ofExcept (recorded (← IO.FS.readBinFile file)))}"
    return 0
  let cs := if profile == "plain" then [] else [FileConsumer.withReads "entry" reader]
  runFlags arguments false (fun p => if p.toString == file then cs else [])
