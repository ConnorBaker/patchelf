import FileResult
open Patchelf Elf CLI ClassView MappedPathSet RoleAppend
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let dest := file++".offered"
    match publication src "x".toUTF8 dest file with
    | .error why => IO.println s!"{file} refused: {why}"
    | .ok ⟨out,q⟩ =>
      let r := q.original
      let role := q.target
      IO.println s!"{file} accepted: field index {r.code}, named={String.fromUTF8? r.named} linked={role.linked.size} mapped={(role.worlds.flatMap Prod.snd).length}"
      IO.FS.writeBinFile dest out
