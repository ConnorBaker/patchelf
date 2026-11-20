import Inhabited
import PublicCommand
open Patchelf.Research.TinyInterpreter
def main (args : List String) : IO UInt32 := do
  let [input,expectOut] := args | return 64
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile expectOut
  IO.println s!"source matches canonical {src == canonical}; output matches encoded proposed layout {dst == output}"
  return if src == canonical && dst == output then 0 else 1
