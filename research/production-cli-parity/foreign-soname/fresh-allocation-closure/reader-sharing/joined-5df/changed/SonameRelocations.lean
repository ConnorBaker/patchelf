import Relocations
import SonameProjection
namespace Patchelf.Research.Soname
open Patchelf.Elf ClassView StoredNeeded DirectRelocations

private theorem extents_frame (v : View) (src : ByteArray) (ws : Words)
    (h : Licensed src ws (MappedElection.support src v)) :
    v.dynamicExtents (emit src ws) v.pht.pos = v.dynamicExtents src v.pht.pos := by
  unfold View.dynamicExtents
  apply Array.toList_inj.mp
  simp only [Array.toList_filterMap,Array.toList_range]
  have cong {xs : List Nat} {f g : Nat → Option Span} (eq : ∀ i ∈ xs, f i = g i) :
      xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons,eq x (by simp),ih (fun i hi => eq i (by simp [hi]))]
  apply cong
  intro i hi
  have eq := program_field v src ws h i (by simpa using hi)
  unfold View.phBase at eq
  rw [eq]

/-- Qualify the relocation check from the original ELF, the proposed stored-row words,
    and their concrete file-backed support. All computational reads consume the source. -/
def qualifyRelocations (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) :
    Except String (PLift (retainRuntimeRelocations src (emit src ws) = .ok ())) := do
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
  let ⟨projected,newRows⟩ ← qualifyRows v.format src ws area rows.size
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
  return ⟨retain_eq_sample v.format observed
    (direct v src e rows header mode ext.1 ext.2 active seen)
    (direct v (emit src ws) e projected geo.1 (geo.2.1.trans mode)
      ((extents_frame v src ws frames).trans ext.1) ext.2 activeOut (obs.symm.trans seen))⟩
end Patchelf.Research.Soname
#print axioms Patchelf.Research.Soname.qualifyRelocations
