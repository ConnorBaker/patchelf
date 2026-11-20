import Relocations
import AllocationBacking
import SonameProjection
namespace Patchelf.Research.PathPublication
open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.Soname DirectRelocations

def qualifyFields (f : Format) (src : ByteArray) (ws : Words) (area : Span) (n : Nat) :
    Except String {rs // f.rows (emit src ws) area = .ok rs} := do
  let field := fun i => fun k => f.dynamic.locate k (area.pos+i*f.dynamic.size)
  let spans := (List.range (n+1)).flatMap fun i => [field i .tag,field i .value]
  let ⟨lic⟩ ← demand (Licensed src ws (cellSupport ws spans)) "changed dynamic field"
  let ⟨shape⟩ ← demand (area.within src.size = true ∧ area.len%f.dynamic.size = 0 ∧ n < area.len/f.dynamic.size) "incomplete dynamic table"
  let atField := fun i k => f.read (planned src ws (field i k)) 0 (field i k).len
  let rows := Array.ofFn (fun i : Fin n => (atField i .tag,atField i .value))
  let ⟨live⟩ ← demand (∀ i : Fin n, atField i .tag ≠ 0) "inactive predicted dynamic tag"
  let ⟨stop⟩ ← demand (atField n .tag = 0) "missing predicted terminator"
  have value (i : Nat) (hi : i ≤ n) (k : Slot) (hk : k = .tag ∨ k = .value) :
      f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) k = atField i k := by
    have mem : field i k ∈ spans := by
      apply List.mem_flatMap.mpr
      exact ⟨i,List.mem_range.mpr (by omega),by rcases hk with rfl|rfl <;> simp⟩
    have h := planned_read (src := src) (ws := ws) mem lic
    simp only [atField,← h.1]
    have kept := (field i k).read_bytes (emit src ws) (by simpa using h.2) f 0 (field i k).len (by omega)
    simpa [Format.field,field] using kept.symm
  return ⟨rows,by
    apply DynamicRows.decode_rows _ _ _ _ (by simpa using shape.1) shape.2.1 (by simpa [rows] using shape.2.2)
    · intro i
      have hi : i.val < n := by simpa [rows] using i.isLt
      simpa [rows] using And.intro (live ⟨i.val,hi⟩)
        (And.intro (value i.val (by omega) .tag (Or.inl rfl)) (value i.val (by omega) .value (Or.inr rfl)))
    · simpa [rows] using (value n (by omega) .tag (Or.inl rfl)).trans stop⟩

def qualifyObserved (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v)
    (predictedCount : Option Nat := none) :
    Except String (PLift (retainRuntimeRelocations src (emit src ws) = .ok () ∧
      retainRuntimeRelocations (emit src ws) src = .ok () ∧ view (emit src ws) = .ok v)) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨directMode⟩ ← demand ((v.i386Pages src).isNone = true) "requires direct runtime mapping"
  let ⟨frames⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed selector field"
  let extents := v.dynamicExtents src v.pht.pos
  let some e := extents[0]? | throw "missing direct DYNAMIC"
  let ⟨ext⟩ ← demand (extents = #[e] ∧ e.len ≠ 0) "requires one nonempty direct DYNAMIC"
  let ⟨area,ha⟩ ← marked (v.backing src e.pos (e.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨rows,old⟩ ← marked (v.format.rows src area)
  let ⟨projected,newRows⟩ ← qualifyFields v.format src ws area (predictedCount.getD (rows.size+1))
  let ⟨kept⟩ ← demand ((tags.all fun k =>
    rows.filter (·.1 == k) == projected.filter (·.1 == k)) = true) "changed relocation coordinates"
  have same (k) (mem : k ∈ tags) : coord rows k = coord projected k := by
    have h := eq_of_beq (List.all_eq_true.mp kept k mem)
    unfold coord
    rw [h]
  let ⟨live⟩ ← demand (Licensed src ws (supports v src rows)) "changed runtime relocation record"
  let ⟨observed,seen⟩ ← marked (v.observeRelocationRows src none rows sample)
  let geo := MappedElection.selectors src ws v (eq ▸ hf) header frames
  have mode := Option.isNone_iff_eq_none.mp directMode
  have active : v.activeRuntimeRows src e.pos e.len none = .ok rows := by
    simp [View.activeRuntimeRows,View.runtimeOrigin,ha,old,
      bind,Except.bind,pure,Except.pure]
  have activeOut : v.activeRuntimeRows (emit src ws) e.pos e.len none = .ok projected := by
    simp [View.activeRuntimeRows,View.runtimeOrigin,backing v src ws frames,ha,newRows,
      bind,Except.bind,pure,Except.pure]
  have obs := observe_eq v src (emit src ws) rows projected sample same
    (framed_bytes v src ws rows live (backing v src ws frames))
  have oldSample := direct v src e rows header mode ext.1 ext.2 active seen
  have newSample := direct v (emit src ws) e projected geo.1 (geo.2.1.trans mode)
    ((SonameAllocation.planned_extents v _ _ (program_field v src ws frames)).trans ext.1)
    ext.2 activeOut (obs.symm.trans seen)
  return ⟨retain_eq_sample v.format observed oldSample newSample,
    retain_eq_sample v.format observed newSample oldSample,geo.1⟩

def qualifyRelocationsBoth (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) :
    Except String (PLift (retainRuntimeRelocations src (emit src ws) = .ok () ∧
      retainRuntimeRelocations (emit src ws) src = .ok ())) :=
  (fun yes => ⟨⟨yes.down.1,yes.down.2.1⟩⟩) <$> qualifyObserved v src ws header

def qualifyRelocations (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) :
    Except String (PLift (retainRuntimeRelocations src (emit src ws) = .ok ())) :=
  (fun pair => ⟨pair.down.1⟩) <$> qualifyRelocationsBoth v src ws header

theorem reverse_from_records {v : View} {src : ByteArray} {ws : Words} {header : view src = .ok v}
    (q : (qualifyRelocations v src ws header).isOk = true) :
    retainRuntimeRelocations (emit src ws) src = .ok () := by
  cases e : qualifyRelocationsBoth v src ws header with
  | ok w => exact w.down.2
  | error => simp [qualifyRelocations,e,Functor.map,Except.map,Except.isOk,Except.toBool] at q

theorem view_from_records {v : View} {src : ByteArray} {ws : Words} {header : view src = .ok v}
    (q : (qualifyRelocations v src ws header).isOk = true) : view (emit src ws) = .ok v := by
  cases e : qualifyObserved v src ws header with
  | ok w => exact w.down.2.2
  | error => simp [qualifyRelocations,qualifyRelocationsBoth,e,Functor.map,Except.map,Except.isOk,Except.toBool] at q

end Patchelf.Research.PathPublication
