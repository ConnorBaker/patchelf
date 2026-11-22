import ClassEarlier
open Patchelf Elf ClassView CLI PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "SOURCE DEST")
  let raw := "$ORIGIN/../lib".toUTF8
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let a := forceArgs raw dest #[file]
  let o : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let some body := storedMode? src raw pe.elf true | throw (IO.userError "expected stored result")
  let restored ← restorePathOutput a o src pe.elf (FileTrailer.split src pe.elf) body
  flagFile a o ⟨file⟩
  let actual ← IO.FS.readBinFile dest
  IO.println s!"raw-valid={(validateBytes body).isOk} restore-changed={restored != body} issued-restored={actual==restored} issued-valid={(validateBytes actual).isOk} issued-size={actual.size}"
