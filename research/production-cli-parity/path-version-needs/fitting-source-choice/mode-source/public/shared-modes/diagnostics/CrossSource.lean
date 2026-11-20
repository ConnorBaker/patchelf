import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf Patchelf.Elf.ClassView
private def sites (src : ByteArray) (r : PathNameRole) : Except String (List Nat) := do
  let mut out := []
  for i in [:r.rows.size] do
    let row := r.rows[i]!
    if row.1 == 15 || row.1 == 29 then
      for j in [:8] do
        let pos := r.extent.pos+i*16+j
        let p ← if r.layers.isEmpty then pure pos else do
          match ← initialOffset r.layers src.size pos with
          | some p => pure p
          | none => throw "unbacked path tag"
        out := out ++ [p]
  return out

def main (args : List String) : IO Unit := do
  let [file,dest,tag] := args | throw (IO.userError "expected input output tag")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let mut positions := []
  for r in s.linked do positions := positions ++ (← IO.ofExcept (sites src r))
  for (_,rs) in s.worlds do
    for r in rs do positions := positions ++ (← IO.ofExcept (sites src r))
  let mut out := src
  for (p,i) in positions.zipIdx do
    out := out.set! p (if i%8==0 then UInt8.ofNat tag.toNat! else 0)
  let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing output roles")
  let desired := tag.toNat!
  for r in t.linked do
    unless r.rows.all (fun row => (row.1 != 15 && row.1 != 29) || row.1 == desired) do throw (IO.userError "linked tag mismatch")
  for (_,rs) in t.worlds do
    for r in rs do
      unless r.rows.all (fun row => (row.1 != 15 && row.1 != 29) || row.1 == desired) do throw (IO.userError "mapped tag mismatch")
  IO.FS.writeBinFile dest out
  IO.println (repr (positions.length,t.meaning))
