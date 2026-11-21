import Preparation
import ValueRows
import MappedPath
import PairedRetention
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion
namespace PoolAppend

def Stage.model (o : Source src text) (s : Stage o page tab sizeRow stop tag) : Model :=
  ⟨src,s.words,o.cut,s.delta,o.move,o.v.format⟩

/-- Source row values change at the two selected string coordinates. Append
    the requested tag with its index into the enlarged original pool. -/
def Prepared.rows (o : Source src text) (q : Prepared o tag page) : Array (Nat × Nat) :=
  let rows := o.ids.map fun i =>
    let r := o.v.format.field src o.v.format.dynamic (o.base i)
    (r .tag,r .value)
  ((valueAt (valueAt rows q.tab o.move.addr) q.sizeRow o.move.payload.size).push
    (tag,o.pool.file.len))

structure Sample (p : Model) {rows : Array (Nat × Nat)} where
  frame : p.Frame
  geometry : Geometry p
  active : p.v.activeRuntimeRows p.out geometry.ext.pos geometry.ext.len (some geometry.pages)=.ok rows
  refs : Array (Nat × ByteArray)
  mapped : p.v.mappedRefs p.out geometry.pages geometry.origin=.ok refs
  spelled : refStrings p.move.payload rows=.ok refs
  retained : retainRuntimeRelocations p.src p.out=.ok ()

/-- On the computed field schedule, carry the very buffer returned by the
    literal chronological writer into the mapped path and relocation readers. -/
def Prepared.observe (o : Source src text) (q : Prepared o tag page) :
    Except String (Sample (q.stage.model o) (rows:=q.rows o)) := do
  let p := q.stage.model o
  let ⟨f⟩ ← p.enroll
  let g ← p.geometry f
  let rows := q.rows o
  let ⟨seen⟩ ← p.active f g rows
  let ⟨refs,mapped,spelled⟩ ← p.mappedPath f g rows seen
  let ⟨rel⟩ ← p.relocations f g rows seen
  return ⟨f,g,seen,refs,mapped,spelled,rel⟩

theorem Stage.realizesModel (o : Source src text) (s : Stage o page tab sizeRow stop tag) :
    o.literalStage page tab sizeRow stop tag=.ok (s.delta,(s.model o).out) := s.realized
end PoolAppend
#print axioms PoolAppend.Prepared.observe
