import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (args : List String) : IO Unit := do
  let file :: rest := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let .ok (some s) := pathNameSource src | throw (IO.userError "source roles")
  let text := "$ORIGIN/../lib/long-directory-name".toUTF8
  let a : FlagArgs := {values := [("--output",.inl "output"),("--set-rpath",.inr text)],files := #[file]}
  for name in rest do
    let out ← IO.FS.readBinFile name
    let result := do
      let _ ← PathOccurrences.check src s text false out
      let (bytes,_) ← pathOrNeededBytes a {outputPath:=some "output"} src out
      need (out==bytes) "prepared another file"
    IO.println (match result with | .ok _ => "accepted" | .error why => why)
