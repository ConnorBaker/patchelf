import AllocationRelocations
import SonameAllocationMachine
import RetainedSegments

namespace Patchelf.Research.SonameAllocation
open Elf ClassView DirectRelocations SourceStage ClassWrites ProductionInsertion

private def checkWires (v w : View) (src payload : ByteArray) (p : PathPlacement) (prog : Nat → Slot → Nat) :
    (qs : List (Nat × Nat)) → Except String (PLift (∀ q ∈ qs, Nonempty (Wire v w src payload p prog q)))
  | [] => return ⟨by simp⟩
  | q::qs => do
    let wire ← readWire v w src payload p prog q
    let ⟨rest⟩ ← checkWires v w src payload p prog qs
    return ⟨by intro r hr; rcases List.mem_cons.mp hr with rfl|mem; exact ⟨wire⟩; exact rest _ mem⟩

theorem direct_of_machine (v : View) (bs : ByteArray)
    (h : v.format.field bs v.format.header 0 .machine ≠ 3) : v.i386Pages bs = none := by
  simp [View.i386Pages,View.linuxI386,beq_eq_false_iff_ne.mpr h,guard]

private theorem active_of_rows (v : View) (bs : ByteArray) (e a : Span) (rs : Rows)
    (back : v.backing bs e.pos (e.len/v.format.dynamic.size*v.format.dynamic.size) = .ok a)
    (rows : v.format.rows bs a = .ok rs) : v.activeRuntimeRows bs e.pos e.len none = .ok rs := by
  simp only [View.activeRuntimeRows,View.runtimeOrigin,back,rows,bind,Except.bind,pure,Except.pure]

structure Keep (v w : View) (src payload : ByteArray) (p : PathPlacement) (old new : Rows) where
  ext : Span
  len : ext.len ≠ 0
  area : Span
  numeric : RowsRead v src payload p area new
  machine : v.format.field src v.format.header 0 .machine ≠ 3
  oldExtent : v.dynamicExtents src v.pht.pos = #[ext]
  plannedExtent : declaredDynamics w.segments.size (loadFields v src p) = #[ext]
  oldActive : v.activeRuntimeRows src ext.pos ext.len none = .ok old
  plannedDyn : w.backingWith src.size (loadFields v src p) ext.pos
    (ext.len/v.format.dynamic.size*v.format.dynamic.size) = .ok area
  coords : ∀ k ∈ tags, coord old k = coord new k
  wires : ∀ q ∈ wireRefs old, Nonempty (Wire v w src payload p (loadFields v src p) q)
  seen : Array (RelocationTable × Bool)
  source : v.observeRelocationRows src none old sample = .ok seen
  segments : RetainedSegments.Resources v src p payload
  files : ∀ i (hi : i < v.segments.size), RetainedSegments.foreign v.segments[i] = true →
    ∃ retained, w.segments[i]? = some retained ∧ retained.file = v.segments[i].file

def admitKeep (v w : View) (src payload : ByteArray) (p : PathPlacement) (old new : Rows)
    (shape : Shape v w) : Except String (Keep v w src payload p old new) := do
  let prog := loadFields v src p
  let xs := v.dynamicExtents src v.pht.pos
  let some e := xs[0]? | throw "missing runtime DYNAMIC"
  let ⟨ext⟩ ← FreshSoname.requireFact (xs = #[e] ∧ e.len ≠ 0) "ambiguous runtime DYNAMIC"
  let ⟨newExt⟩ ← FreshSoname.requireFact (declaredDynamics w.segments.size prog = #[e]) "relocated runtime DYNAMIC"
  let n := e.len/v.format.dynamic.size*v.format.dynamic.size
  let ⟨a,ha⟩ ← StoredNeeded.marked (v.backing src e.pos n)
  let ⟨b,hb⟩ ← StoredNeeded.marked (w.backingWith src.size prog e.pos n)
  let ⟨same⟩ ← FreshSoname.requireFact (a = b) "active DYNAMIC mapping changes"
  let ⟨rows,hr⟩ ← StoredNeeded.marked (v.format.rows src a)
  let ⟨r⟩ ← FreshSoname.requireFact (rows = old) "original DYNAMIC differs"
  let ⟨num⟩ ← admitRows v src payload p a new
  let ⟨foreign⟩ ← FreshSoname.requireFact (v.format.field src v.format.header 0 .machine ≠ 3) "i386 paged observer"
  let ⟨coords⟩ ← FreshSoname.requireFact (∀ k ∈ tags, old.filter (·.1 == k) = new.filter (·.1 == k)) "changed relocation coordinates"
  let ⟨wires⟩ ← checkWires v w src payload p prog (wireRefs old)
  let ⟨seen,got⟩ ← StoredNeeded.marked (v.observeRelocationRows src none old sample)
  let ⟨segs⟩ ← FreshSoname.requireFact (RetainedSegments.admitted v src p payload = true) "retained segment overlap"
  let ⟨files⟩ ← FreshSoname.requireFact (∀ i : Fin v.segments.size, RetainedSegments.foreign v.segments[i] = true →
    (w.segments[i.val]'(by rw [shape.segmentCount]; exact i.isLt)).file = v.segments[i].file) "retained segment moved"
  return ⟨e,ext.2,a,num,foreign,ext.1,newExt,
    active_of_rows v src e a old ha (r ▸ hr),
    same.symm ▸ hb,fun k hk => by unfold coord; rw [coords k hk],wires,seen,got,
    RetainedSegments.admitted_sound _ _ _ _ segs,fun i hi h => ⟨_,getElem?_pos w.segments i (by rw [shape.segmentCount]; exact hi),files ⟨i,hi⟩ h⟩⟩

theorem outputProgram {v w src payload area p pool mid} (g : Geometry v src payload area p)
    (shape : Shape v w) (built : originalStage v src p pool payload = .ok mid) :
    let out := copyPool payload mid p.off
    out.size = src.size ∧ ∀ i < w.segments.size, w.format.field out w.format.program (w.phBase i) = loadFields v src p i := by
  intro out
  obtain ⟨_,m,run,size,_,ph,_⟩ := allocated v src payload area p pool 1 g
  have eq : m = mid := Except.ok.inj (run.symm.trans built)
  subst m
  refine ⟨size,fun i hi => ?_⟩
  funext k
  simpa only [View.phBase,shape.format,shape.pht] using ph ⟨i,by simpa only [shape.segmentCount] using hi⟩ k

theorem kept {v w src payload area p pool mid old new} (g : Geometry v src payload area p)
    (reads : ViewReads v src payload p) (shape : Shape v w)
    (planned : projectedView v src p = .ok w) (source : view src = .ok v)
    (built : originalStage v src p pool payload = .ok mid) (h : Keep v w src payload p old new) :
    let out := copyPool payload mid p.off
    retainRuntimeRelocations src out = .ok () ∧ RetainedSegments.check v w src out = .ok () := by
  intro out
  obtain ⟨size,fields⟩ := outputProgram g shape built
  have ps := planned_extents w out _ fields
  have read := allocated_rows g built h.numeric
  have back := (planned_backing w out src.size _ size fields _ _).trans h.plannedDyn
  have active : w.activeRuntimeRows out h.ext.pos h.ext.len none = .ok new := by
    exact active_of_rows w out h.ext h.area new (by simpa only [shape.format] using back) (by simpa only [shape.format] using read)
  have obs := selected_records g built shape.format shape.pht shape.segmentCount _ _ _ h.coords h.wires fields
  have mode : w.format.field out w.format.header 0 .machine ≠ 3 := by rw [machine_field g reads shape built]; exact h.machine
  have fresh := direct w out h.ext new ((allocated_view g reads built).trans planned)
    (direct_of_machine _ _ mode) (ps.trans h.plannedExtent) h.len active (obs.trans h.source)
  have oldProof := direct v src h.ext old source (direct_of_machine _ _ h.machine) h.oldExtent h.len h.oldActive h.source
  obtain ⟨_,same,keep⟩ := RetainedSegments.original_retained v src p pool payload g.owners g.fits g.copyFits h.segments
  cases Except.ok.inj (same.symm.trans built)
  exact ⟨retain_eq_sample _ _ oldProof (by simpa only [shape.format] using fresh),RetainedSegments.check_success _ _ _ _ h.files keep⟩

#print axioms kept
end Patchelf.Research.SonameAllocation
