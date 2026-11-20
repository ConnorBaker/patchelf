import DefaultPhase
import FittingFromInput
open Patchelf Patchelf.Elf ClassView Patchelf.CLI StoredNeeded ResolutionCache.Phases
open CacheFitImage OriginalComparison
def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "original file, request and native target required")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let parts := FileTrailer.split src pe.elf
  let some a := sourceReady parts.body pe.elf | throw (IO.userError "original cache setup")
  let some ⟨next,_⟩ := typedReadSource parts.body a.x.val a.valid a.enough pe.elf pe.isValid a.n
    | throw (IO.userError "original cache-erased type setup")
  let ⟨roles,fresh,_⟩ ← IO.ofExcept (CacheRoles.acquireSource a)
  let opts : Options := { forceRpath := false }
  let s ← IO.ofExcept (fitSource opts parts.body text a.x.val a.valid next.elf roles fresh)
  let _ ← IO.ofExcept (defaultPhase parts.body text a next s rfl)
  let target ← IO.FS.readBinFile expected
  let words := s.words ++ a.x.val
  unless emit src words == target do throw (IO.userError "qualified output differs from ordinary command output")
  IO.println s!"{s.words.length} fitting writes + {a.x.val.length} original cache writes; native {target.size} bytes equal"
