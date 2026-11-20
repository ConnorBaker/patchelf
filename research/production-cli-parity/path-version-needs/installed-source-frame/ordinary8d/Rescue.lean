import PublicPlace
open Patchelf.Elf ClassView VersionSupport Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [source,request,ordinary,poisoned,output] := args | throw (IO.userError "source request ordinary poisoned output")
  let src ← IO.FS.readBinFile source
  let text := request.toUTF8
  let normal ← IO.FS.readBinFile ordinary
  let corrupt ← IO.FS.readBinFile poisoned
  let s := (← IO.ofExcept (publicPlace src text false)).val
  match PathOccurrences.check src s text false corrupt with
  | .error why => IO.println s!"first check rejected={why}"
  | .ok _ => throw (IO.userError "corrupted import accepted")
  let e ← IO.ofExcept (PathOccurrences.evidence src text false)
  let out ← IO.ofExcept (e.place src text false none (fun _ => .ok corrupt))
  let out ← IO.ofExcept (PathOccurrences.check src s text false out)
  IO.FS.writeBinFile output out
  let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing published names")
  let before ← IO.ofExcept (PathVersionNeeds.atSource src s)
  let after ← IO.ofExcept (PathVersionNeeds.atSource out t)
  let old ← IO.ofExcept (PathVersionNeeds.importsAt src s before)
  let fresh ← IO.ofExcept (PathVersionNeeds.importsAt out t after)
  IO.println s!"changed={out != src} acceptedPoison={out == corrupt} equalsNormal={out == normal} path={MappedPathSet.normalize t.meaning == MappedPathSet.setMeaning s.meaning text false} demands={before == after} imports={old == fresh} counts={old.map fun w => w.2.map Array.size}"
