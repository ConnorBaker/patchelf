import ValidatedFirst
open Patchelf Elf Encoder ClassView CLI MappedPathSet PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let raw := "$ORIGIN/../lib".toUTF8
  let q := LayoutValidity.fromOriginal src raw e
  let parts := FileTrailer.split src e
  let holes := (parts.holes.filter (FileTrailer.hasData src)).size
  IO.println s!"holes={holes} body=size {parts.body.size}/{src.size} qualification {match q with | .ok _ => "ok" | .error m => m}"
  if let .ok ⟨t,_⟩ := StoredPolicy.originalTable src raw e then
    let out := encodeBody t
    let .ok (.bytes actual) := replaceMultiplePathsBytes {forceRpath:=true} src e raw
      | throw (IO.userError "writer refused elected table")
    let os := (osPathPayloads src).toOption.bind fun xs => (osPathPayloads out).toOption.map (xs==·)
    unless actual==out do throw (IO.userError "writer disagrees")
    let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
    let original := (check src source raw true src).isOk
    let retained := (check src source raw true out).isOk
    IO.println s!"originalCheck={original} freshCheck={retained}"
    IO.println s!"sizes {encodedFileSize t}/{src.size}; changed {src != out}; valid {(validateBytes out).isOk}; wire {(LayoutValidity.fromTable t).isOk}; OS {os}; nonempty {(!src.isEmpty)}"
