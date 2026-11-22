import Patchelf.CLI.Flags

open Patchelf.CLI Patchelf.Elf

def inspect (src : ByteArray) : Except String String := do
  let e := (← (parse src).mapError parseErrorMessage).elf
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  match addPathRequest? a src e with
  | none => return "no request"
  | some (.uniform _) => return "uniform"
  | some (.perRole s arg named) =>
    let ready ← storedRoleAppend a {} src e s arg named
    return s!"per-role: {ready.size} bytes"

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  match inspect (← IO.FS.readBinFile path) with
  | .error why => IO.println why; return 1
  | .ok what => IO.println what; return 0
