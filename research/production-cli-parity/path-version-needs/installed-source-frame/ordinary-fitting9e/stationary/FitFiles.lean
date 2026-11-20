import FitElection
import Patchelf.Elf.Adapter
import Patchelf.Elf.Ops.ReplacePath
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [input,request,normal] := args | throw (IO.userError "expected original/request/normal")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readBinFile request
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let v ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
  let some (lo,hi) := exclusivePath? src e v none (some text) | throw (IO.userError "no original exclusive path")
  let some poolSec := e.dynstrIdx >>= fun i => e.sections[i]? | throw (IO.userError "missing original section")
  let span := Span.mk (poolSec.offset.val+lo) (hi+1-lo)
  let cell := (rewritePathRange v.dynstr.bytes lo hi text).extract lo (hi+1)
  let ws := [(span,cell)]
  let s := (← IO.ofExcept (VersionSupport.Fitting.paths src text false ws)).val
  let emitted := emit src ws
  let some t ← IO.ofExcept (pathNameSource emitted) | throw (IO.userError "missing actual target")
  IO.println s!"originalSlot=({lo},{hi}) file={span.pos} size={cell.size} changed={emitted != src} equalsNative={emitted == (← IO.FS.readBinFile normal)} path={MappedPathSet.normalize t.meaning == MappedPathSet.setMeaning s.meaning text false} policies={MappedPathSet.policies t == MappedPathSet.policies s}"
