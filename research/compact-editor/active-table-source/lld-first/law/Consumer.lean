import LockedIndex
import Editor.Dynamic
open Editor Header Dynamic

private def pool (b : ByteArray) := do
  return (← Section.namedEntry b ".dynstr".toUTF8).file.bytes b

private def check (src planned out : ByteArray) (path : ByteArray) (duplicate : Bool) : Except String (Nat × Nat × Nat) := do
  let a ← Section.namedEntry src ".init_array".toUTF8
  let original ← (format src).read src a.file.pos (format src).width
  let base ← pool src
  let projected := LockedIndex.realize base path original
  let installed ← pool planned
  let final ← pool out
  if !duplicate && (projected != installed || projected != final) then throw "full pool differs from its forecast"
  let some (_,elected) := (← prefixWords out).find? (·.1 == 29) | throw "no RUNPATH"
  let active ← Dynamic.read out
  let expected := if duplicate then 2000 else original
  if elected != expected || (← StringPool.lookup final elected) != path ||
      (← StringPool.lookup final original) != path || (← printPath? out) != some path ||
      !active.contains (29,path) then throw "path readers disagree"
  if clean : 0 ∉ path.data then
    let preferred := StringPool.internAt final original path clean
    if preferred.index != original || preferred.bytes != final then throw "required index lost"
  else throw "embedded NUL in RUNPATH"
  return (original,elected,final.size)

def main (args : List String) : IO Unit := do
  let [src,prepared,out,path,duplicate] := args | throw <| IO.userError "expected source, prepared, result, path, duplicate"
  let (.ok result) := check (← IO.FS.readBinFile src) (← IO.FS.readBinFile prepared) (← IO.FS.readBinFile out)
    path.toUTF8 (duplicate == "duplicate") | throw <| IO.userError "original and result check failed"
  IO.println (repr result)
