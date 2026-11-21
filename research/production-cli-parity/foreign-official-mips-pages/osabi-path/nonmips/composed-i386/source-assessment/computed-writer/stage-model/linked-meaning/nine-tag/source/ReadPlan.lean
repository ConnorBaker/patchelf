import StageModel
import LinkedReader
import AppendNames
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image
namespace PoolAppend
set_option maxHeartbeats 600000

abbrev Source.numeric (o : Source src text) := o.ids.map fun i =>
  let r := o.v.format.field src o.v.format.dynamic (o.base i)
  (r .tag,r .value)

theorem Prepared.poolEnd (o : Source src text) (q : Prepared o tag page) :
    (o.pool.file.bytes src).size=o.pool.file.len ∧
    (o.pool.file.bytes src)[(o.pool.file.bytes src).size-1]?=some 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,positive,last,_⟩ := q.profile
  obtain ⟨fit,zero⟩ := getElem?_eq_some_iff.mp last
  have full : o.pool.file.pos+o.pool.file.len≤src.size := by omega
  have size : (o.pool.file.bytes src).size=o.pool.file.len := by
    simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left full]
  refine ⟨size,?_⟩
  rw [size,getElem?_pos _ _ (by rw [size]; omega)]
  simp only [Span.bytes,ByteArray.getElem_extract]
  exact congrArg some (by simpa only [Nat.add_sub_assoc (by omega : 1≤o.pool.file.len)] using zero)

structure ReadPlan (o : Source staged raw) (q : Prepared o tag page) (enrolled : Nat → Bool) where
  refs : Array (Nat × ByteArray)
  linked : (q.stage.model o).v.dynamicStrings (q.stage.model o).out enrolled=.ok (refs.push (tag,InterpSection.visible raw))
  runtime : runtimeStrings (q.stage.model o).v (q.stage.model o).out enrolled=.ok (refs.push (tag,InterpSection.visible raw))
  roles : (q.stage.model o).v.stringRoles (q.stage.model o).out enrolled=.ok (List.replicate 3 (refs.push (tag,InterpSection.visible raw)))

def Prepared.readPlan (o : Source staged raw) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) (enrolled : Nat → Bool) : Except String (ReadPlan o q enrolled) := do
  let p := q.stage.model o
  let old := o.pool.file.bytes staged
  let ⟨refs,stagedRead⟩ ← getRead (refStrings old o.numeric enrolled)
  let safe := fun j => (o.numeric[j]?).all fun r => !enrolled r.1
  let ⟨rights⟩ ← demand (enrolled tag=true ∧ safe q.tab=true ∧ safe q.sizeRow=true)
    "source pool coordinates select enrolled string rows"
  have apart (i : Fin o.numeric.size) (ok : enrolled o.numeric[i].1=true) (j : Nat) (no : safe j=true) : i.val ≠ j := by
    rintro rfl
    change (o.numeric[i.val]?).all _=true at no
    rw [getElem?_pos o.numeric i.val i.isLt] at no
    change (!enrolled o.numeric[i].1)=true at no
    rw [ok] at no; contradiction
  let ⟨linked⟩ ← p.linked s.frame s.geometry (q.rows o) s.active
  have ⟨len,last⟩ := q.poolEnd o
  let new := refs.push (tag,InterpSection.visible raw)
  have spell : refStrings o.move.payload (q.rows o) enrolled=Except.ok new := by
    change refStrings (old++raw.push 0) ((valueAt (valueAt o.numeric q.tab o.move.addr) q.sizeRow o.move.payload.size).push (tag,o.pool.file.len)) enrolled = _
    rw [←len]
    exact appendReferences enrolled old raw o.numeric _ _ _ _ tag rights.1 (fun i hi =>
      ⟨apart i hi _ rights.2.1,apart i hi _ rights.2.2⟩) stagedRead
  have l := (linked enrolled).trans spell
  have m : p.v.mappedRefs p.out s.geometry.pages s.geometry.origin enrolled=Except.ok new := (s.mappedFor enrolled).trans spell
  have pages : p.v.i386Pages p.out=some s.geometry.pages := s.geometry.mapped
  have roles : p.v.i386ProgramRoles p.out s.geometry.pages=Except.ok [s.geometry.origin,s.geometry.origin] := s.geometry.selected
  have rolesRead : p.v.stringRoles p.out enrolled=Except.ok [new,new,new] := by
    simp [View.stringRoles,l,pages,roles,m,bind,Except.bind,pure,Except.pure]
  have dedup (i : Nat) : [i,i].eraseDups=[i] := by simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  return ⟨refs,l,by
    change runtimeStrings p.v p.out enrolled=Except.ok new
    simp [runtimeStrings,pages,View.i386ProgramOrigins,roles,dedup,m,
    Functor.map,Except.map,bind,Except.bind,need,pure,Except.pure],rolesRead⟩

end PoolAppend
#print axioms PoolAppend.Prepared.readPlan
