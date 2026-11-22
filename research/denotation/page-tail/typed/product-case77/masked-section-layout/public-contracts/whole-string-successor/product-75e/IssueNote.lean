import DataRoles
open Patchelf Elf CLI ClassView PackageRpath.Publication
def main (argv : List String) : IO Unit := do
  let [file,destination] := argv | throw (IO.userError "source destination")
  let raw := "$ORIGIN/../lib".toUTF8
  let a := forceArgs raw destination #[file]
  let opt : Options := {forceRpath:=true,outputPath:=some ⟨destination⟩}
  let src ← IO.FS.readBinFile file
  flagFile a opt ⟨file⟩
  let out ← IO.FS.readBinFile destination
  let before ← IO.ofExcept (roleNotes src)
  let after ← IO.ofExcept (roleNotes out)
  IO.println s!"actual published {out.size} bytes, roleNotes identical={before==after}, validated={(validateBytes out).isOk}"
