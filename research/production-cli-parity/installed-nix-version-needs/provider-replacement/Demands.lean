import Patchelf.Elf.Schemas
import Lean.Data.Json
open Patchelf.Elf Lean

private def text (pool : StringTable) (offset : UInt32) : IO String := do
  let some name := pool.lookup offset.toNat >>= String.fromUTF8? | throw (IO.userError "invalid fixture name")
  return name

private def demands (file : String) (geom : List String) (old new : String) : IO Json := do
  let [start,width,roots,ps,pn] ← geom.mapM (fun s => do
    let some v := s.toNat? | throw (IO.userError "invalid geometry")
    return v) | throw (IO.userError "expected five numbers")
  let data ← IO.FS.readBinFile file
  if start+width > data.size || ps+pn > data.size then throw (IO.userError "file bounds")
  let pool := Decode.decodeStringTable data ps pn
  let rs := Decode.decodeVerneedChain (data.extract start (start+width)) 0 roots
  if rs.size != roots then throw (IO.userError "short root chain")
  let rows ← rs.mapM fun r => do
    if r.aux.size != r.vn_cnt.toNat then throw (IO.userError "short auxiliary chain")
    let name ← text pool r.vn_file
    let aux ← r.aux.mapM fun a => do
      return Json.arr #[toJson a.vna_hash.toNat,toJson a.vna_flags.toNat,toJson a.vna_other.toNat,toJson (← text pool a.vna_name)]
    return Json.arr #[toJson r.vn_version.toNat,toJson (if name == old then new else name),Json.arr aux]
  return Json.arr rows

def main (args : List String) : IO Unit := do
  let [roster] := args | throw (IO.userError "expected TSV")
  for line in (← IO.FS.readFile roster).splitOn "\n" do
    if line.isEmpty then continue
    let key :: file :: old :: new :: geometry := line.splitOn "\t" | throw (IO.userError "bad row")
    IO.println (key ++ "\t" ++ (← demands file geometry old new).compress)
