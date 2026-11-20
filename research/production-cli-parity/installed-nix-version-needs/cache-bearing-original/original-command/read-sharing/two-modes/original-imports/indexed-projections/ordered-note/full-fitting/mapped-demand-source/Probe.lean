import CacheNeed
import ShiftedRole
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds MappedPathSet
private def probe (src dst : ByteArray) (ws : Words) : Except String (Bool × Bool × List (Nat × Bool × List String × List String)) := do
  unless (emit src ws).data == dst.data do throw "wrong schedule"
  let some s ← pathNameSource src | throw "unsupported original"
  let some t ← pathNameSource dst | throw "unsupported final"
  let mut seen := []
  let ⟨valid⟩ ← Patchelf.Research.Soname.demand (Licensed src ws []) "unlicensed"
  for ((p,rs),(q,ts)) in s.worlds.zip t.worlds do
    unless p = q && rs.length = ts.length do throw "different worlds"
    for (r,u) in rs.zip ts do
      let ds ← PathVersionNeeds.role src s.view r
      let dt ← PathVersionNeeds.role dst t.view u
      let error := match CacheRoles.keepNeed src ws s.view t.view r u with
        | .error why => [why] | .ok _ => []
      let built ← CacheRoles.runtimeRead src ws valid s.view r.layers r.phtOrigin r.rows.size
      let planned := {r with extent:=built.extent, rows:=built.rows, pool:=built.pool, strings:=built.refs}
      let shift := match FitRights.checkShift src ws valid s.view r planned with
        | .error why => [why] | .ok _ => []
      unless planned.rows == u.rows && planned.pool.data == u.pool.data do throw "projection differs from actual target"
      seen := seen ++ [(p,ds == dt,error,shift)]
  return (s.meaning == t.meaning, policies s == policies t,seen)
def main (args : List String) : IO Unit := do
  let [dir,variant] := args | throw (IO.userError "directory root|offset")
  if variant == "offset" then
    let src ← IO.FS.readBinFile (dir++"/original")
    let mid ← IO.FS.readBinFile (dir++"/same")
    let dst ← IO.FS.readBinFile (dir++"/different")
    let arg := (← IO.FS.readFile (dir++"/args")).trimAscii.toString.splitOn " "
    let [cell,_,changed] := arg.map String.toNat! | throw (IO.userError "fields")
    let ix : Words := [(⟨cell,4⟩,mid.extract cell (cell+4))]
    let one : Words := [(⟨changed,1⟩,dst.extract changed (changed+1))]
    for (label,a,b,ws) in [("duplicate",src,mid,ix),("otherProvider",mid,dst,one)] do
      IO.println s!"{label} {repr (← IO.ofExcept (probe a b ws))}"
    return
  let src ← IO.FS.readBinFile (dir++"/source")
  let mid ← IO.FS.readBinFile (dir++"/moved")
  let dst ← IO.FS.readBinFile (dir++"/different")
  let arg := (← IO.FS.readFile (dir++"/args")).trimAscii.toString.splitOn " "
  let [p,v,q,w] := arg.map String.toNat! | throw (IO.userError "fields")
  let fmt : Format := ⟨true,false⟩
  let move : Words := [(⟨p,8⟩,encode fmt 8 v)]
  let name : Words := [(⟨q,4⟩,encode fmt 4 w)]
  for (label,a,b,ws) in [("identity",src,src,[]),("moved",src,mid,move),("provider",mid,dst,name)] do
    let result ← IO.ofExcept (probe a b ws)
    IO.println s!"{label} {repr result}"
