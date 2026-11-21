import Publish
import Patchelf.Elf.SourceInsertion.RowDecoder
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion
namespace CacheRemoval
attribute [local irreducible] refStrings keptDynamicStrings
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

/-- Decode source-derived retained rows through the actual scalar assignment model. -/
def rowsAt (p : Model) (g : p.Frame) (area : Span) (rows : Array (Nat×Nat)) :
 Except String (PLift (p.format.rows p.out area=.ok rows)) := do
 let f := p.format
 let width := f.dynamic.size
 let ⟨fit⟩ ← demand (area.pos+area.len≤p.size ∧ area.len%width=0 ∧ rows.size<area.len/width) "dependency DYNAMIC extent"
 let ⟨cells⟩ ← demand (∀ i : Fin rows.size, p.support f.dynamic (area.pos+i.val*width) ∧ rows[i].1≠0 ∧
   p.row f.dynamic (area.pos+i.val*width) .tag=rows[i].1 ∧ p.row f.dynamic (area.pos+i.val*width) .value=rows[i].2) "dependency source row assignment"
 let ⟨stop⟩ ← demand (p.support f.dynamic (area.pos+rows.size*width) ∧ p.row f.dynamic (area.pos+rows.size*width) .tag=0) "dependency source stop"
 return ⟨CompactProof.decode_rows f p.out area rows (by simpa [Span.within,placed_size _ _ g.install] using fit.1) fit.2.1 fit.2.2
  (fun i => ⟨(cells i).2.1,(congrFun (rowAt_eq _ _ g.install (cells i).1) .tag).trans (cells i).2.2.1,
   (congrFun (rowAt_eq _ _ g.install (cells i).1) .value).trans (cells i).2.2.2⟩)
  ((congrFun (rowAt_eq _ _ g.install stop.1) .tag).trans stop.2)⟩

theorem section_frame (v : View) (src out : ByteArray) (ns : ClassView.Section)
 (at_ : v.sections[v.names]?=some ns) (bytes : ns.file.bytes out=ns.file.bytes src) :
 v.section out name=v.section src name := by simp only [View.section,at_,bytes]

/-- All tests inspect original names, original rows and the source assignment schedule. -/
def linkedRemoval (src : ByteArray) (ws : Words) (f : Format) (names : List ByteArray) :
 Except String { refs // (do (←view (emit src ws)).dynamicStrings (emit src ws))=.ok (keptDynamicStrings names false refs) } := do
 let p := model src ws f
 let ⟨g⟩ ← p.enroll
 match at_ : p.v.sections[p.v.names]? with
 | none => throw "dependency section names"
 | some ns => do
   let ⟨nsKeep⟩ ← demand (Licensed src ws [ns.file]) "dependency changes section names"
   let ⟨dyn,sd⟩ ← getRead (p.v.section src ".dynamic")
   let ⟨pool,sp⟩ ← getRead (p.v.section src ".dynstr")
   let ⟨shape⟩ ← demand (dyn.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dyn.link]? == some pool)=true) "dependency linked pool shape"
   let ⟨poolKeep⟩ ← demand (Licensed src ws [pool.file]) "dependency changes string pool"
   let ⟨old,rd⟩ ← getRead (f.rows src dyn.file)
   let ⟨refs,rr⟩ ← getRead (refStrings (pool.file.bytes src) old)
   let kept := old.filter (keepKey (pool.file.bytes src) names)
   let rows := kept.mapIdx (fun i r => (r.1,p.row f.dynamic (dyn.file.pos+i*f.dynamic.size) .value))
   let ⟨keys⟩ ← demand (enrolled rows=(enrolled old).filter (keepKey (pool.file.bytes src) names)) "dependency retained indices"
   let ⟨decoded⟩ ← rowsAt p g dyn.file rows
   have dn := (section_frame p.v src (emit src ws) ns at_ (emit_read nsKeep (by simp))).trans sd
   have pn := (section_frame p.v src (emit src ws) ns at_ (emit_read nsKeep (by simp))).trans sp
   have decode : f.rows (emit src ws) dyn.file=.ok rows := fixed_out ▸ decoded
   have observed := refs_removed (pool.file.bytes src) names old rows refs rr keys
   return ⟨refs,by
    rw [show view (emit src ws)=.ok p.v from fixed_out ▸ p.parsed g]
    simp only [bind,Except.bind]
    unfold View.dynamicStrings
    rw [dn,pn]
    simp only [bind,Except.bind,shape.1,show ((6:Nat)==8)=false from by decide,Bool.false_eq_true,if_false,
    shape.2.1,shape.2.2,beq_self_eq_true,Bool.and_self,if_true,pure,Except.pure]
    change (do let r ← f.rows (emit src ws) dyn.file; refStrings (pool.file.bytes (emit src ws)) r) = _
    rw [decode,emit_read poolKeep (by simp)]
    exact observed⟩
end CacheRemoval
