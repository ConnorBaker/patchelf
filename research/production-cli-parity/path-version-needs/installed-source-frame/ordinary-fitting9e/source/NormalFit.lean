import FitPublic
open Patchelf.Elf ClassView MappedPathSet Patchelf.CLI VersionSupport.Fitting
def main (args : List String) : IO Unit := do
  let [original,request,expected] := args | throw (IO.userError "original/request/native output")
  let src ← IO.FS.readBinFile original
  let text ← IO.FS.readBinFile request
  let opts : Options := {}
  let result := (← IO.ofExcept (ordinaryPlace src text opts)).val
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let ev ← IO.ofExcept (PathOccurrences.evidence src text opts.forceRpath)
  let actual ← IO.ofExcept (ev.place src text opts.forceRpath none (fun _ => ordinary opts src text e))
  let actual ← IO.ofExcept (PathOccurrences.check src result.1 text opts.forceRpath actual)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
  let some t ← IO.ofExcept (pathNameSource actual) | throw (IO.userError "missing emitted roles")
  let before ← IO.ofExcept (PathVersionNeeds.atSource src s)
  let after ← IO.ofExcept (PathVersionNeeds.atSource actual t)
  let imports ← IO.ofExcept (PathVersionNeeds.importsAt src s before)
  let newImports ← IO.ofExcept (PathVersionNeeds.importsAt actual t after)
  IO.println s!"requestSize={text.size} sourceCertificate=true changed={src != actual} equalsCertified={actual == result.2} equalsNative={actual == (← IO.FS.readBinFile expected)} requested={normalize t.meaning == setMeaning s.meaning text opts.forceRpath} parents={before.1.map List.length} version={after == before} imports={imports.map (fun w => w.2.map Array.size)} equalImports={newImports == imports}"
