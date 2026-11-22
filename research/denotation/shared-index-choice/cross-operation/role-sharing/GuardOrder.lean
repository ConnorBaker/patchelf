import RoleSites
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [oldFile,changed] := args | throw (IO.userError "source and proposal")
  let old ← IO.FS.readBinFile oldFile
  let out ← IO.FS.readBinFile changed
  let first : Except String Unit := do
    let some s ← pathNameSource old | throw "missing source"
    let some r := s.linked[0]? | throw "no original role"
    let v ← view out
    let tab ← v.section out ".dynamic"
    let pool ← v.section out ".dynstr"
    let rows ← v.format.rows out tab.file
    match h : pathRoleStrings (pool.file.bytes out) rows with
    | .error error => throw error
    | .ok strings =>
      let role : PathNameRole := ⟨tab.file,0,[],rows,pool.file.bytes out,#[],strings,#[]⟩
      let _ ← OrdinaryNames.role role (OrdinaryNames.requested "$ORIGIN:x".toUTF8 r.strings) h
      return ()
  IO.println s!"{repr (first : Except String Unit)} {repr ((pathNameSource out).map (fun _ => ()))}"
