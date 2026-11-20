import OldQualify
import ForcedRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI OriginalComparison.ForceCLI
private def run (src text : ByteArray) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "invalid original ELF")
  let opts := {singleOptions "out" false with forceRpath := force}
  let source ← OriginalComparison.qualify opts src text pe.elf
  let word := source.words.map fun (span,b) => (span.pos, span.len, b.data.toList)
  let read := source.reads.map fun span => (span.pos, span.len)
  return reprStr (source.slot.tags,source.lo,source.hi,word,read)
def main (args : List String) : IO Unit := do
  let [file,operand,mode] := args | throw (IO.userError "source, request, and mode required")
  let src ← IO.FS.readBinFile file
  let req ← IO.FS.readBinFile operand
  match run src req (mode=="rpath") with
  | .ok value => IO.println value
  | .error err => IO.println ("refused " ++ err)
