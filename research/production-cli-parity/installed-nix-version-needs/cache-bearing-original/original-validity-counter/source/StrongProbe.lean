import CacheDrop
import Patchelf.Elf.Validate
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  IO.println s!"{file}: source validateBytes={repr (validateBytes src)}"
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "sourceReady declines")
  let some h := projectedHeader src a.x.val | throw (IO.userError "header declines")
  let m := typedModel src a.x.val h
  IO.println s!"sourceReady PASS; predictedIsValid={decide m.IsValid}; strtabs={decide m.strtabsWellFormed}; phnum={h.phnum}"
  let out := emit src a.x.val
  IO.println s!"last source={src[56]?} emitted={out[56]?}; actual parse={repr ((parse out).map (fun _ => ())) }"
  IO.FS.writeBinFile (file++".drop") out
