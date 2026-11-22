import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def main (argv : List String) : IO UInt32 := do
  let [src,dest,text] := argv | return 2
  let input ← IO.FS.readBinFile src
  let .files a ← parseFlagArgs ["--set-rpath",text,"--output",dest,src] {} true | return 3
  let care := FileConsumer.retain "declared package object" fun b => do
    let some s ← pathNameSource b | throw "missing path roles"
    MappedPathSet.initialObjectsAt b s
  let opts : Options := {outputPath := some dest, consumers := [care]}
  let offer := admittedStored? a opts input (fun _ _ _ _ => some none)
  if let some ready := offer then IO.FS.writeBinFile dest ready.val.1
  IO.println (reprStr [offer.isSome,(validateBytes input).isOk])
  return 0
