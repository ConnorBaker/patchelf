import Batteries.Tactic.OpenPrivate
import Editor.Dynamic
open Editor Header Dynamic
open private Image image Image.ps Image.value Image.relativeReads Image.relocationReads from Editor.Dynamic

def inputs (src : ByteArray) := do
  let v ← image src
  let table : Area := ⟨← Image.value v 36, ← Image.value v 35⟩
  let packed ← Image.relativeReads v src [4096] table
  let all ← Image.relocationReads v src [4096] true []
  let inputs ← (table :: packed.destinations).mapM fun a => do
    let (_, pos) ← Linkage.mapped (Image.ps v) a
    return src.extract pos (pos + a.len)
  return (packed.destinations, all.destinations, inputs)

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "need two files")
  let .ok (ds, all, bytes) := inputs (← IO.FS.readBinFile a) | throw (IO.userError "unqualified original")
  let .ok fresh := inputs (← IO.FS.readBinFile b) | throw (IO.userError "unqualified edit")
  unless ds.length == 4 && ds.all (·.len == 8) && ds.all all.contains && fresh == (ds, all, bytes) do
    throw (IO.userError "packed base/bitmap, input addends or write destinations differ")
  IO.println s!"{ds.length} packed destinations, {all.length} total; table and implicit addends identical"
