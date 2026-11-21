import Patchelf.CLI.Flags
import Lean.Data.Json.FromToJson.Basic
open Lean Patchelf Elf CLI ClassView StoredNeeded OrderedAdd
def profile (src : ByteArray) (oldName wanted : String) : Except String Json := do
  let some q := dependencyCursor src | throw "no restart cursor"
  let some s ← MappedRequirements.elect src | throw "no enrolled roles"
  let v := s.view
  let dyn ← v.section src ".dynamic"
  let linked ← v.format.rows src dyn.file
  let names := s.linked.toList.filter (·.1 == 1)
  let ids := linked.toList.filterMap fun (tag,n) => if tag == 1 then some n else none
  let fixed ← v.activeRuntimeRows src q.pos q.len (some s.layers)
  let e := DependencyEdit.request [] [] [(oldName.toUTF8,wanted.toUTF8)]
  let mut roles := [(dyn.file.pos,linked,ids.zip (names.map Prod.snd))]
  for (va,rows) in (q.pos,fixed) :: s.roles.map (·.dynamic) do
    let span ← v.runtimeOrigin (some s.layers) src va ((rows.size+1)*v.format.dynamic.size)
    roles := roles ++ [(span.pos,rows,← mappedNames src s.layers rows)]
  let report ← roles.mapM fun (p,rows,ns) => do
    let offers ← neededSlots src v.format p rows ns e
    let ds := offers.filterMap Sum.getRight?
    need (ds.length == ns.length) "analysis requires equal counts"
    let demands := ds.map fun (atRow,options) =>
      let cell := v.format.dynamic.locate .value atRow
      (cell.pos,v.format.read src cell.pos cell.len,options)
    return Json.mkObj [("rows",toJson rows.size), ("original",toJson (ns.map fun (i,n) => (i,(n.data.toList.map UInt8.toNat)))),
      ("goals",toJson ((e.apply (ns.map Prod.snd)).map (fun x => x.data.toList.map UInt8.toNat))),
      ("demands",toJson demands)]
  return toJson report

def main (args : List String) : IO Unit := do
  let [src,oldName,wanted] := args | throw (IO.userError "FILE OLD_NAME NEW_NAME")
  IO.println (← IO.ofExcept (profile (← IO.FS.readBinFile src) oldName wanted)).compress
