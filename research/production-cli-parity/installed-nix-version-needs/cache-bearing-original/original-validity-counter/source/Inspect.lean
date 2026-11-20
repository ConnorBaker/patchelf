import CacheDrop
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  match parse src with
  | .error e => IO.println s!"{file}: original parse refuses {repr e}"
  | .ok pe =>
   match sourceReady src pe.elf with
   | none => IO.println s!"{file}: sourceReady refuses"
   | some a =>
    let some h := projectedHeader src a.x.val | throw (IO.userError "header")
    let m := typedModel src a.x.val h
    IO.println s!"{file}: sourceReady PASS originalValid=true nextIsValid={decide m.IsValid}; strtabs={decide m.strtabsWellFormed}; dyn={decide m.dynamicWellFormed}; names={decide m.namedSectionsUnique}"
    IO.FS.writeBinFile (file++".drop") (emit src a.x.val)
