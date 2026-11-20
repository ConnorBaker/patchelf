import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [list] := args | throw (IO.userError "inputs")
  for line in (← IO.FS.readFile list).splitOn "\n" do
    let [k,a,b] := line.splitOn "\t" | continue
    let src ← IO.FS.readBinFile a
    let dst ← IO.FS.readBinFile b
    let result : Except String String := do
      let some s ← pathNameSource src | return "outside"
      let some t ← pathNameSource dst | throw "target outside"
      if src == dst then return "unchanged"
      let m ← PathVersionNeeds.atSource src s
      let n ← PathVersionNeeds.atSource dst t
      return if m == n then "same" else "different"
    IO.println s!"{k}\t{repr result}"
