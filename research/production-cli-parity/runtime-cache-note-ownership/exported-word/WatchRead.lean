import Apps
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.Apps
def test (src out text : ByteArray) : Except String String := do
  let some s ← pathNameSource src | throw "expected source roles"
  let path := (MappedPathSet.check src s text false out).map fun _ => true
  let w : Request := [⟨0x30008,4⟩]
  let orig ← observe src w
  let reopened := observe out w
  let gate : Except String Bool := do
    let v ← reopened
    if v != orig then throw "requested mapped application bytes changed"
    return true
  return s!"path={repr path} elected={repr orig} returned={repr reopened} watch={repr gate}"
def main (args : List String) : IO Unit := do
  let src :: text :: fs := args | throw (IO.userError "source text files")
  let input ← IO.FS.readBinFile src
  for f in fs do IO.println s!"{f} {repr (test input (← IO.FS.readBinFile f) text.toUTF8)}"
