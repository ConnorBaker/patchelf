import Patchelf.Elf.NeededReplacement
import Patchelf.Elf.ClassObjects
import Patchelf.Elf.Parser
open Patchelf.Elf ClassView StoredNeeded NeededReplacement

private def run (src : ByteArray) (register : Bool) : Except String (ByteArray × List Span) := do
  let parsed ← (parse src).mapError (fun e => reprStr e)
  let options := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let some r ← request src parsed.elf options | throw "no changed dependency"
  let spans ← if register then declaredObjectFiles (← view src) src else pure []
  let out ← r.apply src parsed.elf none (frame := spans)
  return (out,spans)

def main (args : List String) : IO UInt32 := do
  let [mode,src,dest] := args | return 2
  let original ← IO.FS.readBinFile src
  match run original (mode == "registered") with
  | .error why => IO.eprintln why; return 1
  | .ok (out,spans) =>
    IO.println s!"registered={spans.length} {repr (spans.map fun r => (r.pos,r.len))}"
    IO.FS.writeBinFile dest out
    return 0
