import FileResult
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded RoleAppend

def main (files : List String) : IO Unit := do
  let dest :: files := files | throw (IO.userError "requires destination and originals")
  let arg := "x".toUTF8
  for file in files do
    let src ← IO.FS.readBinFile file
    let chosen := publication src arg dest file
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let status ← try flagFile (args arg dest file) (options dest) file; pure "ok" catch e => pure e.toString
    let out ← IO.FS.readBinFile dest
    let label := (System.FilePath.mk file).fileName.getD file
    match chosen with
    | .error reason =>
      IO.println s!"{label} source={reason} normal={status} sentinel={out == "sentinel".toUTF8}"
    | .ok result =>
      let r := result.2.original
      let route := match r.mode with | .first => "first" | .retry .. => "retry"
      let before ← IO.ofExcept (initialObjects src)
      let after ← IO.ofExcept (initialObjects out)
      let delta := (List.range src.size).filter fun i => src[i]? != out[i]?
      IO.println s!"{label} source={route} code={r.code} normal={status} exact={out == result.1} objects={before == after} delta={delta}"
