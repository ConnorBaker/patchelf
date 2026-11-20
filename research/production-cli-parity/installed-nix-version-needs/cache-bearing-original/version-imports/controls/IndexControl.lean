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
    for (sec,i) in a.old.sections.zipIdx do
      if sec.kind == 0x6ffffffe then
        let actual := emit body a.x.val
        let j := if i < a.n then i else i-1
        let some newSec := a.v.sections[j]? | throw (IO.userError "missing survivor")
        IO.println s!"{input}: original index={i} link={sec.link} sh_info={countAt a.old body i}, survivor index={j} link={newSec.link} sh_info={countAt a.v actual j}, stale ordinal sh_info={countAt a.v actual i}"
