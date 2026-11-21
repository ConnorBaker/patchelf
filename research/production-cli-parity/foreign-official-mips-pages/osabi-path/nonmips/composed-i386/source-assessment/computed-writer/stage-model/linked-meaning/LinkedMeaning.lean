import StageModel
import LinkedReader
import AppendNames
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image
namespace PoolAppend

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

/-- All runtime decisions here concern original extents, rows, and original indices. -/
def Prepared.lookup (o : Source src text) (q : Prepared o tag page) :
    Except String (PLift (refStrings o.move.payload (q.rows o)=
      .ok (q.refs.push (tag,InterpSection.visible text)))) := do
  let old := o.pool.file.bytes src
  have ⟨length,last⟩ := q.poolEnd o
  let ⟨algebra⟩ ← demand (stringRefTag tag=true ∧
    ∀ i : Fin o.numeric.size, stringRefTag o.numeric[i].1=true →
      o.numeric[i].2<old.size ∧ i.val≠q.tab ∧ i.val≠q.sizeRow) "source counted string indices"
  let ⟨actual,table⟩ ← getRead (o.v.format.rows src o.dyn.file)
  let ⟨shape⟩ ← demand (actual=o.numeric) "source active row selection differs"
  let ⟨link⟩ ← demand ((o.v.sections[o.dyn.link]? == some o.pool)=true) "source dynamic link"
  return ⟨by
    obtain ⟨_,_,_,_,_,_,_,_,pk,dk,_⟩ := q.profile
    have oldSeen := q.reference
    rw [View.dynamicStrings,o.named] at oldSeen
    simp [dk,o.strings,pk,link,table,shape,bind,Except.bind,pure,Except.pure] at oldSeen
    change refStrings (old++text.push 0) ((valueAt (valueAt o.numeric q.tab o.move.addr) q.sizeRow o.move.payload.size).push (tag,o.pool.file.len)) = _
    rw [←length]
    exact appendReferences old text o.numeric _ _ _ _ _ last algebra.1 algebra.2 oldSeen⟩

/-- Share the already selected actual active rows and pool window across the
    named section, mapped interpretation, and complete counted operand check. -/
def Prepared.linked (o : Source src text) (q : Prepared o tag page)
    (f : (q.stage.model o).Frame) (w : Geometry (q.stage.model o))
    (active : (q.stage.model o).v.activeRuntimeRows (q.stage.model o).out w.ext.pos w.ext.len (some w.pages)=.ok (q.rows o)) :
    Except String (PLift (
      refStrings o.move.payload (q.rows o)=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      (q.stage.model o).v.dynamicStrings (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      requestedCString (q.stage.model o).out (o.move.file.pos+o.pool.file.len) text=.ok (InterpSection.visible text))) := do
  let p := q.stage.model o
  let ⟨refs⟩ ← q.lookup o
  let ⟨joined⟩ ← p.linked f w (q.rows o) active
  let old := o.pool.file.bytes src
  have length : old.size=o.pool.file.len := (q.poolEnd o).1
  return ⟨refs,joined.trans refs,by
    rw [←length]
    apply request_at
    · rfl
    · exact p.payload f⟩
end PoolAppend
#print axioms PoolAppend.Prepared.linked
namespace PoolAppend
def Prepared.finishedNames (o : Source src text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) :
    Except String (PLift (
      (q.stage.model o).v.dynamicStrings (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      runtimeStrings (q.stage.model o).v (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      requestedCString (q.stage.model o).out (o.move.file.pos+o.pool.file.len) text=.ok (InterpSection.visible text))) := do
  let ⟨refs,linked,req⟩ ← q.linked o s.frame s.geometry s.active
  return ⟨linked,by
    letI : LawfulBEq ByteArray := byteArrayLawfulBEq
    have same := Except.ok.inj (s.spelled.symm.trans refs)
    have mapped := s.mapped.trans (congrArg Except.ok same)
    have dedup (i : Nat) : [i,i].eraseDups=[i] := by simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
    simp [runtimeStrings,s.geometry.mapped,View.i386ProgramOrigins,s.geometry.selected,dedup,mapped,
      Functor.map,Except.map,bind,Except.bind,need,pure,Except.pure],req⟩
end PoolAppend
#print axioms PoolAppend.Prepared.finishedNames
