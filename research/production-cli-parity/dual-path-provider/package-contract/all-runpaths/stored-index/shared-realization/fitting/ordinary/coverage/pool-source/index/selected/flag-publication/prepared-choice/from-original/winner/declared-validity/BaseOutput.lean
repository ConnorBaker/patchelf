import DataRoles
open Patchelf Elf CLI PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [src,dest] := args | throw (IO.userError "SOURCE DEST")
  let request := "$ORIGIN/../lib".toUTF8
  flagFile (forceArgs request dest #[src]) {forceRpath:=true,outputPath:=some ⟨dest⟩} ⟨src⟩
