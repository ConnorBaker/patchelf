import Patchelf.Elf.FileTrailer
import ErasedVersionSections
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases CacheRoles
def main (args : List String) : IO Unit := do
  for input in args do
    let src ← IO.FS.readBinFile input
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let body := (FileTrailer.split src pe.elf).body
    let some a := sourceReady body pe.elf | throw (IO.userError "original cache qualification refused")
    let before := roots a.old (countAt a.old body)
    let projected := roots a.v (fun i => Projection.field body a.x.val a.v.format a.v.format.sectionTable (a.v.shBase i) .info)
    let r ← IO.ofExcept (PathVersionNeeds.sections body a.old)
    let _ ← IO.ofExcept (keepVersionSections a)
    let got ← IO.ofExcept (PathVersionNeeds.sections (emit body a.x.val) a.v)
    IO.println s!"{input}: cache {a.n}, oldRows={a.old.sections.size}, newRows={a.v.sections.size}, groups={before.length}/{projected.length}, actual={r.map List.length}/{got.map List.length}."
