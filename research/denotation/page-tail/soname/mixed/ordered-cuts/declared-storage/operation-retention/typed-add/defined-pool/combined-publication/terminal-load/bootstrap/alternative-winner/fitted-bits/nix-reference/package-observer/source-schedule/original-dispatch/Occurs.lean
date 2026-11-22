import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI StoredNeeded
/-- At each real path occurrence retain or assign the original value word using the acquired occurrence request. -/
def selectedRows (src : ByteArray) (s : PathNameSource) (r : PathNameRole) (linked : Bool) (text : ByteArray) : Except String Words := do
  let f := s.view.format
  let wanted ← PathOccurrences.roleGoal src s.view r linked text false
  let mut words := []
  let mut seen := 0
  for ((tag,old),row) in r.rows.zipIdx do
    unless pathStringTag tag do continue
    let some (after,some value) := wanted[seen]? | throw "missing row"
    seen := seen+1
    unless pathTag tag do continue
    let base := r.extent.pos+row*f.dynamic.size
    let here ← if linked then pure (Span.mk base f.dynamic.size) else s.view.runtimeOrigin (some r.layers) src base f.dynamic.size
    let tab := StringTable.mk r.pool
    let idx := if tab.lookup old == some value then some old else (List.range r.pool.size).find? (fun n => tab.lookup n == some value)
    let some i := idx | throw "missing stored spelling"
    words := (f.dynamic.locate .value here.pos,encode f (f.dynamic.locate .value here.pos).len i)::
      (f.dynamic.locate .tag here.pos,encode f (f.dynamic.locate .tag here.pos).len after)::words
  return words

def alt (src text : ByteArray) : Except String ByteArray := do
  let some s ← pathNameSource src | throw "no roles"
  let p ← MappedPathSet.prepare src s 29 true
  let linked ← s.linked.toList.mapM fun r => selectedRows src s r true text
  let runtime ← (s.worlds.flatMap Prod.snd).mapM fun r => selectedRows src s r false text
  DynamicRows.write src (linked++runtime).flatten p.reads
