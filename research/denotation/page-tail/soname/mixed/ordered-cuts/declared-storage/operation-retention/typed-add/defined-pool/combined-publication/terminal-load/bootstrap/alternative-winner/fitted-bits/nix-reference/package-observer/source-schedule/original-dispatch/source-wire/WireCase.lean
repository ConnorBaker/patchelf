import StoredWire
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI StoredNeeded
def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let src ← IO.FS.readBinFile path
  let .ok pe := parse src | throw (IO.userError "original parse")
  let .ok (some s) := pathNameSource src | throw (IO.userError "original roles")
  let .ok (ws,_,_) := originalStoredRows src "sampled".toUTF8 pe.elf s | throw (IO.userError "original schedule")
  for (key,words) in [("actual",ws),("out-of-bounds",ws.map fun w => if w.1.pos == 448 then (w.1,encode s.view.format 8 44) else w)] do
    let r := PackageRpath.Wire.sourceWire src words
    IO.println s!"{key} words={words.length} source={repr (validateBytes src)} forecast={repr (r.map fun _ => ())} emitted={repr (validateBytes (emit src words))}"
  return 0
