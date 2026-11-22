import FileResult
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded RoleAppend
def main (fs : List String) : IO Unit := do
  let dest :: fs := fs | throw (IO.userError "requires destination and originals")
  for f in fs do
    let src ← IO.FS.readBinFile f
    let arg := "x".toUTF8
    let q := (publication src arg dest f).map (·.1)
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let status ← try flagFile (args arg dest f) (options dest) f; pure "ok" catch e => pure e.toString
    let out ← IO.FS.readBinFile dest
    let summary := match q with
      | .error why => s!"qualifier={why}"
      | .ok proposed => s!"qualifier=ok exact={proposed == out}"
    IO.println s!"{(System.FilePath.mk f).fileName.getD f} {summary} flagFile={status} delta={(List.range src.size).filter (fun i => src[i]? != out[i]?)}"
