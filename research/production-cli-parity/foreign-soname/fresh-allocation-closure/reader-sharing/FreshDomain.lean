import FreshCommand
namespace Patchelf.Research.SonameAllocation
open Elf ClassView SourceStage ClassWrites ProductionInsertion StoredNeeded
open SonameVerdef
local instance (a b : Span) : Decidable (Apart a b) := by unfold Apart; infer_instance
local instance (a : SourceStage.Assignment) (q : Span) : Decidable (compatible a q) := by unfold compatible; infer_instance
local instance (v : View) (p : PathPlacement) (b : ByteArray) (q : Span) : Decidable (Readable v p b q) := by
  unfold Readable; infer_instance
local instance (v : View) (p : PathPlacement) (b : ByteArray) (q : Span) : Decidable (ClearDefinitions v p b q) := by
  unfold ClearDefinitions; infer_instance

private theorem oldResult {f file a z} (e : DefinitionArea.denote a f file = .ok z) :
    a.table.bytes file = z.rows ∧
      definitionNames f (a.table.bytes file) a.count ⟨a.strings.bytes file⟩ = .ok z.names := by
  cases r : definitionNames f (a.table.bytes file) a.count ⟨a.strings.bytes file⟩ with
  | error why => simp [DefinitionArea.denote,r,Bind.bind,Except.bind] at e
  | ok ns =>
    simp [DefinitionArea.denote,r,Bind.bind,Except.bind,Pure.pure,Except.pure] at e
    subst z
    exact ⟨rfl,rfl⟩

def originalAdmission (v w : View) (src text : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (tab : Span) (rows : Array (Nat × Nat))
    (du : FreshSoname.DualPlan src w (loadFields v src p) tab (movedPool p (freshPayload src text pool)) rows)
    (vr : view src = .ok v) (numRows : RowsRead v src (freshPayload src text pool) p tab rows)
    (machine : v.format.field src v.format.header 0 .machine ≠ 3) : Except String (Versions src text v w p pool) := do
  let payload := freshPayload src text pool
  let moved := movedPool p payload
  let ⟨d,hd⟩ ← marked (v.linkedDefinitionArea src)
  let ⟨seen,hs⟩ ← marked (d.denote v.format src)
  let ⟨actual,rt⟩ ← marked (Runtime.observe d.table.len src)
  let ⟨sameSource⟩ ← Soname.demand (actual = (seen.rows,seen.names)) "distinct original version interpretations"
  let ⟨nameOwner⟩ ← Soname.demand (d.strings = pool.file) "separate linked definition pool"
  let ⟨clear⟩ ← Soname.demand (ClearDefinitions v p payload d.table) "definition table overlaps planned write"
  let ⟨ix,ixRead⟩ ← marked (uniqueIndex w.sections (·.kind == 0x6ffffffd) "GNU version-definition section")
  let ⟨defs,defsRead⟩ ← stored w.sections[ix]?
  let ⟨strings,stringsRead⟩ ← stored w.sections[defs.link]?
  let ⟨links⟩ ← Soname.demand (ix = d.index ∧ defs.file = d.table ∧ strings.file = moved ∧ strings.kind = 3)
    "different planned linked version storage"
  let ⟨within⟩ ← Soname.demand ((d.table.within src.size && moved.within src.size) = true) "planned extent out of bounds"
  let info := v.format.sectionTable.locate .info (w.shBase ix)
  let ⟨infoReadable⟩ ← Soname.demand (Readable v p payload info) "unreadable planned sh_info"
  let ⟨infoSame⟩ ← Soname.demand (readEdits src v.format (p.assignments v) info = d.count) "changed sh_info"
  let ⟨va,vaRead⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffc)
  let ⟨num,numRead⟩ ← marked (versionDefinitionTagValue rows 0x6ffffffd)
  let ⟨target,addr⟩ ← marked (w.backingWith src.size (loadFields v src p) va d.table.len)
  let ⟨roots⟩ ← Soname.demand (target = d.table ∧ num = d.count) "different planned runtime definition table"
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
    have hva : dynamicValue rows 5 Runtime.coord Runtime.missing = .ok du.va := du.selectedVA
    have hlen : dynamicValue rows 10 Runtime.coord Runtime.missing = .ok du.len := du.selectedSize
    have read : w.directStringRole out Runtime.origin Runtime.coord Runtime.missing = .ok ⟨tab,rows,moved⟩ := by
      simp only [View.directStringRole,du.index,hdr,mapping,du.runtimeTable,du.actualPos,numeric,
        hva,hlen,du.runtimePool,need,beq_self_eq_true,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
    have root : w.backing out va d.table.len = .ok d.table := (mapping ..).trans (roots.1 ▸ addr)
    obtain ⟨raw,all⟩ := oldResult denoted
    change d.table.bytes out = seen.rows at raw
    change definitionNames w.format (d.table.bytes out) d.count ⟨moved.bytes out⟩ = .ok seen.names at all
    rw [raw] at all
    refine ⟨by simp only [Linked.observe,parsed,linked,denoted,Bind.bind,Except.bind],?_⟩
    simp only [Runtime.observe,parsed,direct,Option.isNone_none,need,if_true,read,vaRead,numRead,root,roots.2,
      all,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩


theorem sameAdmission : @originalAdmission = @admitVersions := rfl
end Patchelf.Research.SonameAllocation
namespace Patchelf.Research.FreshSoname
open Elf CLI ClassView SonameAllocation SonameVerdef ProductionInsertion SourceStage StoredNeeded
def originalVersionReady (src text : ByteArray) (page : Nat) : Except String (VersionReady src text page) := do
  let q ← readReady src text page
  let versions ← originalAdmission q.a.v q.w src text (P q.a src text) q.a.pool q.a.dyn.file
    (outputs q.a src text q.old) q.role q.gates.parsed q.rows q.retain.machine
  return ⟨q,versions⟩
def originalPublishing (src text : ByteArray) : Except String (Publishing src text) := do
  let q ← originalVersionReady src text 4096
  let cache ← Cache.prepare q.operation.a.v src (q.operation.a.payload src text) (P q.operation.a src text)
  let ⟨((),ss),hs⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨hf⟩ ← requireFact ((src[4]? == some 1 || src[5]? == some 2) = true) "foreign class dispatch"
  return ⟨q,cache,ss,hs,hf⟩

theorem samePublishing : originalPublishing = readPublishing := rfl
#print axioms samePublishing
end Patchelf.Research.FreshSoname
