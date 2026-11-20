import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [sp,tp,rp] := args | throw (IO.userError "src target operand")
  let src ← IO.FS.readBinFile sp
  let dst ← IO.FS.readBinFile tp
  let raw ← IO.FS.readBinFile rp
  let answer : Except String String := do
    let some s ← pathNameSource src | throw "no source roles"
    let some t ← pathNameSource dst | throw "no target roles"
    let a ← MappedPathSet.initialObjectsAt src s
    let b ← MappedPathSet.initialObjectsAt dst t
    let r := Patchelf.CLI.PathOccurrences.check src s raw false dst
    return s!"file={a.1 == b.1} worlds={a.2 == b.2} check={match r with | .ok _ => "ok" | .error e => e}"
  IO.println (repr answer)
