import PublicPlace
open Patchelf.Elf ClassView VersionSupport Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [input,ordinary,path] := args | throw (IO.userError "expected original, ordinary output and request")
  let src ← IO.FS.readBinFile input
  let bytes ← IO.FS.readBinFile ordinary
  let text := path.toUTF8
  let s := (← IO.ofExcept (publicPlace src text false)).val
  let resource ← IO.ofExcept (PathOccurrences.evidence src text false)
  for candidate in [Except.ok bytes, Except.error "unavailable ordinary candidate"] do
    let out ← IO.ofExcept (resource.place src text false none (fun _ => candidate))
    let out ← IO.ofExcept (PathOccurrences.check src s text false out)
    let some target ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing emitted roles")
    let old ← IO.ofExcept (PathVersionNeeds.atSource src s)
    let new ← IO.ofExcept (PathVersionNeeds.atSource out target)
    let imports ← IO.ofExcept (PathVersionNeeds.importsAt src s old)
    let reimports ← IO.ofExcept (PathVersionNeeds.importsAt out target new)
    let distinctBindings := imports.map fun x => x.2.map Array.size
    IO.println s!"ordinary={candidate.isOk} changed={out != src} equalsNormal={out == bytes} path={MappedPathSet.normalize target.meaning == MappedPathSet.setMeaning s.meaning text false} version={new == old} parents={old.1.map List.length} sameImports={imports == reimports} imported={distinctBindings}"
