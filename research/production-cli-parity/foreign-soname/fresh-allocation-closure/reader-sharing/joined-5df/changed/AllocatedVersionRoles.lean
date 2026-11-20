import AllocatedVerdef
import AllocationRetention
import FreshDual
import VersionInputs

namespace Patchelf.Research.SonameAllocation
open Elf ClassView SourceStage ClassWrites ProductionInsertion StoredNeeded
open SonameVerdef

abbrev freshPayload (src text : ByteArray) (pool : ClassView.Section) := pool.file.bytes src ++ text.push 0
abbrev movedPool (p : PathPlacement) (payload : ByteArray) : Span := ⟨p.off,payload.size⟩

local instance (a b : Span) : Decidable (Apart a b) := by unfold Apart; infer_instance
local instance (a : SourceStage.Assignment) (q : Span) : Decidable (compatible a q) := by unfold compatible; infer_instance
local instance (v : View) (p : PathPlacement) (b : ByteArray) (q : Span) : Decidable (Readable v p b q) := by
  unfold Readable; infer_instance
local instance (v : View) (p : PathPlacement) (b : ByteArray) (q : Span) : Decidable (ClearDefinitions v p b q) := by
  unfold ClearDefinitions; infer_instance

structure Versions (src text : ByteArray) (v w : View) (p : PathPlacement) (pool : ClassView.Section) where
  extent : Nat
  seen : VersionDefinitions
  linkedSource : Linked.observe src = .ok seen
  runtimeSource : Runtime.observe extent src = .ok (seen.rows,seen.names)
  onStage : ∀ {area mid},
    Geometry v src (freshPayload src text pool) area p →
    ViewReads v src (freshPayload src text pool) p → Shape v w → projectedView v src p = .ok w →
    originalStage v src p pool (freshPayload src text pool) = .ok mid →
    let out := copyPool (freshPayload src text pool) mid p.off
    Linked.observe out = .ok seen ∧ Runtime.observe extent out = .ok (seen.rows,seen.names)

private theorem denote_result {f file a z} (e : DefinitionArea.denote a f file = .ok z) :
    a.table.bytes file = z.rows ∧
      definitionNames f (a.table.bytes file) a.count ⟨a.strings.bytes file⟩ = .ok z.names := by
  cases r : definitionNames f (a.table.bytes file) a.count ⟨a.strings.bytes file⟩ with
  | error why => simp [DefinitionArea.denote,r,Bind.bind,Except.bind] at e
  | ok ns =>
    simp [DefinitionArea.denote,r,Bind.bind,Except.bind,Pure.pure,Except.pure] at e
    subst z
    exact ⟨rfl,rfl⟩

def admitVersions (v w : View) (src text : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (tab : Span) (rows : Array (Nat × Nat))
    (du : FreshSoname.DualPlan src w (loadFields v src p) tab (movedPool p (freshPayload src text pool)) rows)
    (vr : view src = .ok v) (numRows : RowsRead v src (freshPayload src text pool) p tab rows)
    (machine : v.format.field src v.format.header 0 .machine ≠ 3) : Except String (Versions src text v w p pool) := do
  let payload := freshPayload src text pool
  let moved := movedPool p payload
  let ⟨d,hd⟩ ← marked (v.linkedDefinitionArea src)
  let ⟨seen,hs⟩ ← marked (d.denote v.format src)
  let ⟨actual,rt⟩ ← marked (Runtime.observe d.table.len src)
  let ⟨sameSource⟩ ← FreshSoname.requireFact (actual = (seen.rows,seen.names)) "distinct original version interpretations"
  let ⟨nameOwner⟩ ← FreshSoname.requireFact (d.strings = pool.file) "separate linked definition pool"
  let ⟨clear⟩ ← FreshSoname.requireFact (ClearDefinitions v p payload d.table) "definition table overlaps planned write"
  let ⟨ix,ixRead⟩ ← marked (uniqueIndex w.sections (·.kind == 0x6ffffffd) "GNU version-definition section")
  let ⟨defs,defsRead⟩ ← stored w.sections[ix]?
  let ⟨strings,stringsRead⟩ ← stored w.sections[defs.link]?
  let ⟨links⟩ ← FreshSoname.requireFact (ix = d.index ∧ defs.file = d.table ∧ strings.file = moved ∧ strings.kind = 3)
    "different planned linked version storage"
  let ⟨within⟩ ← FreshSoname.requireFact ((d.table.within src.size && moved.within src.size) = true) "planned extent out of bounds"
  let info := v.format.sectionTable.locate .info (w.shBase ix)
  let ⟨infoReadable⟩ ← FreshSoname.requireFact (Readable v p payload info) "unreadable planned sh_info"
  let ⟨infoSame⟩ ← FreshSoname.requireFact (readEdits src v.format (p.assignments v) info = d.count) "changed sh_info"
  let ⟨va,vaRead⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffc)
  let ⟨num,numRead⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffd)
  let ⟨target,addr⟩ ← marked (w.backingWith src.size (loadFields v src p) va d.table.len)
  let ⟨roots⟩ ← FreshSoname.requireFact (target = d.table ∧ num = d.count) "different planned runtime definition table"
  return ⟨d.table.len,seen,by simp only [Linked.observe,vr,hd,hs,Bind.bind,Except.bind],sameSource ▸ rt,by
    intro area mid g views shape projected stage out
    have parsed : view out = .ok w := (allocated_view g views stage).trans projected
    obtain ⟨sz,ph⟩ := outputProgram g shape stage
    have size : out.size = src.size := sz
    have field : w.format.field out w.format.sectionTable (w.shBase ix) .info = d.count := by
      simp only [shape.format,Format.field]
      exact (field_result g.owners g.fits stage g.copyFits info infoReadable).trans infoSame
    have linked : w.linkedDefinitionArea out = .ok {d with strings := moved} := by
      have live := within
      simp only [Bool.and_eq_true] at live
      simp only [View.linkedDefinitionArea,ixRead,defsRead,stringsRead,links.2.2.2,links.2.1,links.2.2.1,
        size,live.1,live.2,beq_self_eq_true,Bool.and_true,need,if_true,field,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
      rw [links.1]
    obtain ⟨m,built,den⟩ := allocated_definitions v src text area p pool d 1 seen nameOwner hs g clear
    cases Except.ok.inj (built.symm.trans stage)
    have denoted : ({d with strings := moved} : DefinitionArea).denote w.format out = .ok seen := by
      rw [shape.format]; exact den
    have direct : w.i386Pages out = none :=
      direct_of_machine w out (by rw [show w.format.field out w.format.header 0 .machine = _ from machine_field g views shape stage]; exact machine)
    have mapping := planned_backing w out src.size _ size ph
    have numeric : w.format.rows out tab = .ok rows := by rw [shape.format]; exact allocated_rows g stage numRows
    have hdr : w.format.field out w.format.program (w.phBase du.di) = _ := ph du.di du.valid
    have read : w.directStringRole out Runtime.origin Runtime.coord Runtime.missing = .ok ⟨tab,rows,moved⟩ := du.direct hdr mapping numeric
    have root : w.backing out va d.table.len = .ok d.table := (mapping ..).trans (roots.1 ▸ addr)
    obtain ⟨raw,all⟩ := denote_result denoted
    change d.table.bytes out = seen.rows at raw
    change definitionNames w.format (d.table.bytes out) d.count ⟨moved.bytes out⟩ = .ok seen.names at all
    rw [raw] at all
    refine ⟨by simp only [Linked.observe,parsed,linked,denoted,Bind.bind,Except.bind],?_⟩
    simp only [Runtime.observe,parsed,direct,Option.isNone_none,need,if_true,read,vaRead,numRead,root,roots.2,
      all,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

#print axioms admitVersions
end Patchelf.Research.SonameAllocation
