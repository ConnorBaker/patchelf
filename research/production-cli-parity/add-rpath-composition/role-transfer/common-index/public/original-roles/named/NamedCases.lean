import StoredSource
open Patchelf Elf ClassView CLI RoleAppend
def main (args : List String) : IO UInt32 := do
  let [src,dest] := args | return 2
  match fromOriginal (← IO.FS.readBinFile src) "x".toUTF8 with
  | .error msg => IO.println ("refused: " ++ msg)
  | .ok ⟨out,r⟩ =>
    IO.FS.writeBinFile dest out
    IO.println s!"index={r.code} named={r.named} roles={(rolesOf r.source).length} field={r.site.field.pos}"
  return 0
