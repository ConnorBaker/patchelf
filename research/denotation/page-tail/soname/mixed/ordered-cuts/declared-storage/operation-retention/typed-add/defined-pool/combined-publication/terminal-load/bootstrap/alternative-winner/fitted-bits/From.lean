import Source
open Patchelf Elf ClassView CLI

def main (args : List String) : IO UInt32 := do
  let [src,mask,dest] := args | throw (IO.userError "source mask destination")
  let b ← IO.FS.readBinFile src
  let m := mask.toNat!.toUInt8
  let x := "x".toUTF8
  let a : FlagArgs := {values := [("--set-rpath",.inr x),("--output",.inl dest)], files := #[src]}
  let o : Options := {outputPath:=some dest,consumers:=contexts m}
  let out ← IO.ofExcept (FittedBits.fromSource b x m)
  let ready ← IO.ofExcept (pathOrNeededBytes a o b out)
  IO.println s!"structural={(validateBytes out).isOk} exact={ready.1==out} witness={← IO.ofExcept (entryByte out)}"
  commitPrepared a o src b ready
  return 0
