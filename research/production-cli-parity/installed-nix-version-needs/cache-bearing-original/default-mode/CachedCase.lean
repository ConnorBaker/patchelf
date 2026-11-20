import CachedSame
open Patchelf Patchelf.Elf ClassView Patchelf.CLI StoredNeeded ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "source request expected")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let old ← IO.ofExcept ((parse src).mapError reprStr)
  let (clean,_,some frame) ← IO.ofExcept (ResolutionCache.prepareEdit src old.elf)
    | throw (IO.userError "expected original cache")
  let pe ← IO.ofExcept ((parse clean).mapError reprStr)
  let opts : Options := {forceRpath:=false}
  let plan ← IO.ofExcept (OriginalComparison.qualify opts clean text pe.elf)
  let _ ← IO.ofExcept (OrdinaryFitting.cachedSame (st := cachedState clean pe frame) plan rfl)
  let out := emit clean plan.words
  let native ← IO.FS.readBinFile expected
  unless out == native do throw (IO.userError "derived row output differs from complete command output")
  IO.println s!"actual cache-framed flagPathResult derived; {plan.words.length} writes; {native.size} bytes equal"
