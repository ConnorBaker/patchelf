module
public import Patchelf.Elf.ClassObjects
public import Patchelf.Elf.ClassCacheNotes
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- A declaration in an original symbol table, in the caller's enrollment order. -/
abbrev ObjectId := Nat × Nat

/-- Each page retains the ordered loader roles and each requested object's value.
    A linked NOBITS declaration has no corresponding section bytes. -/
structure PackageObjectReads where
  linked : List (Option Span)
  worlds : List (Nat × List (List Span))

def packageObjectReads (src : ByteArray) (ids : List ObjectId) : Except String PackageObjectReads := do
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

def PackageObjectReads.frame (r : PackageObjectReads) : List Span :=
  (r.linked.filterMap id ++ r.worlds.flatMap (fun w => w.2.flatten)).eraseDups

def PackageObjectReads.meaning (r : PackageObjectReads) (src : ByteArray) :=
  (r.linked.map (Option.map (·.bytes src)),r.worlds.map fun w =>
    (w.1,w.2.map (List.map (·.bytes src))))

end Patchelf.Elf.ClassView
