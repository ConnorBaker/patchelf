import SourceResume
import CacheDrop
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "sourceReady declines")
  let some h := projectedHeader src a.x.val | throw (IO.userError "header declines")
  let survivor := sourceSurvivors src a.x.val a.valid pe.elf pe.isValid a.n h
  IO.println s!"{file}: survivor={survivor.isSome}"
  let result := typedReadSource src a.x.val a.valid a.enough pe.elf pe.isValid a.n
  IO.println s!"original-derived typedRead={result.isSome}; original typedRead={(typedRead src a.x.val a.valid a.enough).isSome}"
