import FreshAdd
open Patchelf Elf ClassView MappedPathSet CLI RoleAppend
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  let src ← IO.FS.readBinFile file
  let arg := "x".toUTF8
  match fresh src arg with
  | .error e => IO.println ("denied: "++e); return 1
  | .ok ⟨out,q,t,_⟩ =>
    let .ok (some actual) := pathNameSource out | return 3
    unless normalize actual.meaning == expected arg q.source && normalize actual.meaning == normalize t.meaning do return 4
    IO.println s!"index={q.code}, roleCount={(rolesOf t).length}, words={q.words.length}"
    IO.FS.writeBinFile dest out
    return 0
