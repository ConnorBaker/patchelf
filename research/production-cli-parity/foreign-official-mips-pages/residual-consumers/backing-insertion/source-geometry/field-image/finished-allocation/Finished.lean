import Chosen
import Reads
import RetainedSegments
import Repair
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
structure FinishRights (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray))
    (p : PlacementImage) (es : List Assignment) where
  nameArea : Span
  pool : ClassView.Section
  rows : Array Row
  dyn : Fin (projected o.v p es).segments.size
  poolOwner : Fin (projected o.v p es).segments.size
  dynOwner : Fin (projected o.v p es).segments.size
  geometry : Geometry o.v p (o.move b text) es
  names : NameSource o.v p (o.move b text) es nameArea
  dynamic : Selected o.v p es nameArea ".dynamic" o.dyn
  strings : Selected o.v p es nameArea ".dynstr" pool
  linked : o.dyn.kind=6 ∧ pool.kind=3 ∧ ((projected o.v p es).sections[o.dyn.link]? == some pool)=true
  moved : pool.file=(o.move b text).file
  oldSize : (o.pool.file.bytes b).size=o.pool.file.len
  active : RowProfile p (o.move b text) es o.dyn.file rows
  mapped : Direct o.v p (o.move b text) es o.dyn.file rows dyn poolOwner dynOwner
  role : refStrings (o.move b text).payload rows=.ok (changed refs (visibleText text))
  segments : SegmentRights o.v p (o.move b text) es
  repair : (∃ old i r, DebugSource o.v p (o.move b text) es o.dyn old rows i r) ∨
    ∃ old, p.format.rows b o.dyn.file=.ok old ∧ old.any (fun (tag,_) => tag==0x70000035)=false

private theorem resultOf (b text : ByteArray) (page : Nat) (p : PlacementImage) (k : ByteArray → Except String ByteArray)
    (h : prepareInsertion b text 15 false none page false true none false false true=.ok (.placed p k))
    (em : p.emit=.ok out) (done_ : k out=.ok out) : insertDynamicString b text 15 false none page false true (mipsPath:=true)=.ok out := by
  change prepareInsertion b text 15 false none page false true none false false true >>= Insertion.run = _
  rw [h]
  change (p.emit >>= k)=_
  rw [em]; exact done_

set_option maxHeartbeats 1200000 in
theorem finishedChoice (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page)
    (c : Chosen o b text refs page)
    (r : FinishRights o b text refs c.plan (extractWords c.plan.operations.writes.toList)) :
    ∃ out, c.plan.emit=.ok out ∧ insertDynamicString b text 15 false none page false true (mipsPath:=true)=.ok out ∧
      (o.move b text).file.bytes out=o.pool.file.bytes b++text.push 0 ∧
      (do (← view out).dynamicStrings out)=.ok (changed refs (visibleText text)) ∧
      (do runtimeStrings (← view out) out)=.ok (changed refs (visibleText text)) := by
  let p := c.plan
  let m := o.move b text
  let es := extractWords p.operations.writes.toList
  change FinishRights o b text refs p es at r
  obtain ⟨out,em,_,poolBytes,_,_⟩ := image p m es c.profile
  have v := fresh o.v p m es c.profile r.geometry em
  have names := namedCounted o.v p m es c.profile r.geometry r.names r.dynamic r.strings
    r.linked r.moved r.rows r.active em r.role
  have mapped := directCounted o.v p m es c.profile r.geometry em _ _ r.active r.mapped r.role
  have debug_ : repairMipsRldMap o.v b (projected o.v p es) out=.ok out := by
    rcases r.repair with ⟨old,i,rel,debug_⟩ | ⟨old,read,absent⟩
    · have repaired_ := repaired o.v p m es c.profile r.geometry r.names r.dynamic em r.rows r.active debug_
      rw [v] at repaired_
      simpa only [← c.staged] using repaired_
    · exact noDebug _ _ b out _ old h.dynamic read absent
  have opaque_ := keptSegments _ _ _ _ c.profile em r.segments
  have request := request_at m.file out (o.pool.file.bytes b) text rfl poolBytes
  rw [r.oldSize] at request
  have done_ := c.concludes _ out v debug_ names request mapped (c.staged ▸ opaque_)
  refine ⟨out,em,?_,poolBytes,?_,?_⟩
  · exact resultOf b text page p c.finish c.chosen em done_
  · rw [v]; exact names
  · rw [v]; exact mapped
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.finishedChoice
