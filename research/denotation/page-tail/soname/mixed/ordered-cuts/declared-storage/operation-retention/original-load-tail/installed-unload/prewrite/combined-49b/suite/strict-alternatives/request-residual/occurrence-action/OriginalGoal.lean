import Old
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.PathOccurrences
def originalGoal (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) :
    Except String PathNameMeaning := do
  if !multiple s then
    return MappedPathSet.requestMeaning s.meaning (InterpSection.visible raw) force raw.isEmpty
  let linked ← s.linked.mapM fun r => originalroleGoal src s.view r true raw force
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page, ← roles.mapM (fun r => originalroleGoal src s.view r false raw force))
  return MappedPathSet.normalize {s.meaning with linked,worlds}

def originalCheckCounted (src : ByteArray) (s target : PathNameSource) (raw : ByteArray)
    (force : Bool) : Except String Unit := do
  if !raw.data.contains 0 then return
  if !multiple s then
    return ← need (MappedPathSet.retainsCounted target raw) "section path does not retain full counted operand"
  need (s.linked.size == target.linked.size) "counted path section count differs"
  for (before,after) in s.linked.zip target.linked do
    -- Full raw is distinguishable from every original first-NUL spelling.
    let edited := MappedPathSet.paths (← originalroleGoal src s.view before true raw force raw)
    let rows := after.rows.filter (fun r => pathTag r.1)
    need (rows.size == edited.size) "counted path occurrence count differs"
    for ((_,text),(_,index)) in edited.zip rows do
      if text == some raw then
        need (after.pool.extract index (index+raw.size+1) == raw.push 0) "counted path bytes differ"

