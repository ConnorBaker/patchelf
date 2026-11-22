import Source
open Patchelf Elf ClassView CLI

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let a : FlagArgs := {values := [("--set-rpath",.inr "x".toUTF8)],files := #[file]}
  let mut values : List Nat := []
  for i in [:256] do
    let mask := i.toUInt8
    let opts : Options := {consumers:=contexts mask}
    let out ← IO.ofExcept (FittedBits.fromSource src "x".toUTF8 mask)
    let ready ← IO.ofExcept (pathOrNeededBytes a opts src out)
    IO.ofExcept (checkFileContext opts src ready.1)
    unless ready.1 == out && (validateBytes out).isOk do throw (IO.userError "changed or invalid proposal")
    let operand ← IO.ofExcept (entryByte out)
    unless operand == (FittedBits.choose 114 88 mask).toNat do throw (IO.userError "predicted operand differs")
    unless values.contains operand do values := operand :: values
  IO.println s!"256 source masks and fresh reads, distinct values={repr values.mergeSort}"
