import Patchelf.CLI.PathOccurrences
import Patchelf.CLI.PathRows
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.CLI
def originaleditPathRows (input : ByteArray) (e : ElfFile) (pool : StringTable) (rows : Array DynEntry)
    (index : Nat) (other : Option Nat) (raw : ByteArray) (row : DynEntry) : Except CliError (Array DynEntry) := do
  let also ← other.filterM fun _ => do
    let some source := rows[index]? | throw (Run.badPrecondition "replace path" "missing source path")
    let start := source.value.toNat
    let some old := pool.lookup start | throw (Run.badPrecondition "replace path" "invalid source path")
    if old == raw then return false
    if old.size < raw.size then return true
    upstreamPathShared input e pool (start + old.size)
  return rows.mapIdx fun n d =>
    if n == index then row else if also == some n then { d with value := row.value } else d
namespace PathOccurrences
def originalroleGoal (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (raw : ByteArray) (force : Bool) (written : ByteArray := InterpSection.visible raw) : Except String PathStrings := do
  let path := written
  let tag := if force then 15 else 29
  let refs := r.strings
  let (some i,other) := ShrinkPath.occurrences refs.zipIdx (·.1.1) Prod.snd (!force)
    | return if raw.isEmpty then refs else refs.push (tag,some path)
  let some (_,some old) := refs[i]? | throw "invalid selected path occurrence"
  let converted := refs.set! i (tag,some path)
  if old == raw then return converted
  let some j := other | return converted
  let some (_,index) := (r.rows.filter (fun row => pathStringTag row.1))[i]?
    | throw "missing selected path index"
  return if raw.size > old.size || (← shared src v r linked (index+old.size)) then
    converted.set! j (15,some path) else converted
end PathOccurrences
end Patchelf.CLI
