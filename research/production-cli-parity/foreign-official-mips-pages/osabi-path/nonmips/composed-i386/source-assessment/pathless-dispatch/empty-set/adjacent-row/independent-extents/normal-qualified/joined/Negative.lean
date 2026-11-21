import GroupedConstruction
open Patchelf Elf ClassView CLI I386Construction
def reject : IO Unit := do
  let bytes ← IO.FS.readBinFile "200-200-200"
  let .ok v := view bytes | throw <| IO.userError "view"
  let .ok dyn := v.section bytes ".dynamic" | throw <| IO.userError "section"
  for (desc,src) in [("row-tag",bytes.set! (dyn.file.pos+200) 1),("row-value",bytes.set! (dyn.file.pos+204) 1)] do
    let cert := mainCommand src "$ORIGIN/libs" false false
    let f : System.FilePath := desc
    IO.FS.writeBinFile f src
    IO.FS.writeBinFile "sentinel" "sentinel".toUTF8
    let result ← _root_.main ["--set-rpath","$ORIGIN/libs","--set-os-abi","SYSV","--output","sentinel",desc]
    let saved ← IO.FS.readBinFile "sentinel"
    match cert with
    | .ok _ => throw <| IO.userError "unexpected source admission"
    | .error e =>
      unless result != 0 && saved=="sentinel".toUTF8 do throw <| IO.userError "published rejected output"
      IO.println s!"{desc}: {e}; ordinary={result}; original destination preserved"
#eval reject
