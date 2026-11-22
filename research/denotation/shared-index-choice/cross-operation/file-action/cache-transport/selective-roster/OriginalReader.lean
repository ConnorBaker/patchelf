import Patchelf.Elf.PackageObjectReads
open Patchelf.Elf.ClassView
namespace SelectRoster
def prior (src : ByteArray) (ids : List ObjectId) : Except String PackageObjectReads := do
  let v ← view src
  let roster ← objectLocations v src
  let objects ← ids.mapM fun id => do
    let some obj := roster.find? (fun o => (o.table,o.symbol) == id) | throw "missing enrolled symbol occurrence"
    need (obj.file.all (·.within src.size)) "enrolled object outside file"
    return obj
  let worlds ← activeWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let mapped ← worlds.mapM fun (w : Nat × List (List LoadPages × Nat)) => do
    let (page,roles) := w
    return (page,← roles.mapM fun (q : List LoadPages × Nat) => do
      objects.mapM fun o => v.runtimeOrigin (some q.1) src o.memory.pos o.memory.len)
  return ⟨objects.map (·.file),mapped⟩

end SelectRoster
