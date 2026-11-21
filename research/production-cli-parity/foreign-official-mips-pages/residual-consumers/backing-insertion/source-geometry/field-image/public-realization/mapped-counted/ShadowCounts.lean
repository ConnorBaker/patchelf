import MappedCounted
open Patchelf Elf ClassView Fields Fields.Columns Patchelf.Research.Growth
def main (args : List String) : IO Unit := do
  let [file,expected] := args | throw (IO.userError "original expected-tail")
  let b ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view b)
  let named ← IO.ofExcept (countedPaths b 14)
  let complete ← IO.ofExcept (countedWorlds b 14)
  let ws ← IO.ofExcept (phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both)
  let old := ("$ORIGIN/libs".toUTF8.push 0++"X".toUTF8).push 0
  let new_ := ("$ORIGIN/libs".toUTF8.push 0++expected.toUTF8).push 0
  let linked ← IO.ofExcept (v.dynamicStrings b)
  let direct ← IO.ofExcept (runtimeStrings v b)
  let actual ← IO.ofExcept (v.mipsRoles b false)
  unless named==#[old] && complete==[(4096,[#[new_],#[new_]])] && direct==linked && actual.length==1 &&
    actual.all (fun (_,rs) => rs.all (fun (_,refs) => refs==linked)) do throw (IO.userError "count or visible projections")
  IO.println (ws.map (fun w => (w.1,w.2.2)),named,complete,linked.map (fun (k,n) => (k,String.fromUTF8? n)))
