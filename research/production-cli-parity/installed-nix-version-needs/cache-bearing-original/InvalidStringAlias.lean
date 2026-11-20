import PhysicalOwners
import Patchelf.CLI
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [original, dest] := args | throw (IO.userError "requires input and output")
  let src ← IO.FS.readBinFile original
  match validateBytes src with
  | .error e => IO.println ("source validateBytes refused " ++ reprStr e)
  | .ok _ => IO.println "source validateBytes accepted"
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some ready := sourceReady src pe.elf | throw (IO.userError "source refused")
  let (out,_,_) ← IO.ofExcept (prepareEdit src pe.elf)
  unless emit src ready.x.val == out do throw (IO.userError "wrong predicted file")
  match parse out with
  | .ok _ => throw (IO.userError "expected reparsing to fail")
  | .error e => IO.println (repr (src.size, out.size, e))
  IO.FS.writeBinFile dest out
