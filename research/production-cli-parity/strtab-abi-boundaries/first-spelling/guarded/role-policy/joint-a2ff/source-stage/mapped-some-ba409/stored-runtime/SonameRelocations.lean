import Relocations
import AllocationBacking
import SonameProjection
namespace Patchelf.Research.Soname
open Patchelf.Elf ClassView StoredNeeded DirectRelocations

private theorem extents_frame (v : View) (src : ByteArray) (ws : Words)
    (h : Licensed src ws (MappedElection.support src v)) :
    v.dynamicExtents (emit src ws) v.pht.pos = v.dynamicExtents src v.pht.pos :=
  SonameAllocation.planned_extents v _ _ (program_field v src ws h)

/-- Qualify the relocation check from the original ELF, the proposed stored-row words,
    and their concrete file-backed support. All computational reads consume the source. -/
def qualifyTables (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v)
    (nextView : view (emit src ws) = .ok v) (oldPages : v.i386Pages src = none)
    (newPages : v.i386Pages (emit src ws) = none) (frame : Licensed src ws (MappedElection.support src v))
    (project : (a : Span) → Nat → Except String {rs // v.format.rows (emit src ws) a = .ok rs}) :
    Except String (PLift (retainRuntimeRelocations src (emit src ws) = .ok ())) := do
  let extents := v.dynamicExtents src v.pht.pos
  let some e := extents[0]? | throw "missing direct DYNAMIC"
  let ⟨ext⟩ ← demand (extents = #[e] ∧ e.len ≠ 0) "requires one nonempty direct DYNAMIC"
  let ⟨area,ha⟩ ← marked (v.backing src e.pos (e.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨rows,old⟩ ← marked (v.format.rows src area)
  let ⟨projected,newRows⟩ ← project area rows.size
  let ⟨kept⟩ ← demand ((tags.all fun k =>
    rows.filter (·.1 == k) == projected.filter (·.1 == k)) = true) "changed relocation coordinates"
  have same (k) (mem : k ∈ tags) : coord rows k = coord projected k := by
    have h := eq_of_beq (List.all_eq_true.mp kept k mem)
    unfold coord
    rw [h]
  let ⟨live⟩ ← demand (Licensed src ws (supports v src rows)) "changed runtime relocation record"
  let ⟨observed,seen⟩ ← marked (v.observeRelocationRows src none rows sample)
  have active : v.activeRuntimeRows src e.pos e.len none = .ok rows := by
    simp [View.activeRuntimeRows,View.runtimeOrigin,ha,old,
      bind,Except.bind,pure,Except.pure]
  have activeOut : v.activeRuntimeRows (emit src ws) e.pos e.len none = .ok projected := by
    simp [View.activeRuntimeRows,View.runtimeOrigin,backing v src ws frame,ha,newRows,
      bind,Except.bind,pure,Except.pure]
  have obs := observe_eq v src (emit src ws) rows projected sample same
    (framed_bytes v src ws rows live (backing v src ws frame))
  return ⟨retain_eq_sample v.format observed
    (direct v src e rows header oldPages ext.1 ext.2 active seen)
    (direct v (emit src ws) e projected nextView newPages
      ((extents_frame v src ws frame).trans ext.1) ext.2 activeOut (obs.symm.trans seen))⟩
def qualifyRelocations (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v)
    (r : RoleProjection v src ws (sonameRequest · text)) :=
  qualifyTables v src ws header r.targetView r.sourceDirect r.direct r.frame (qualifyRows v.format src ws)

end Patchelf.Research.Soname
#print axioms Patchelf.Research.Soname.qualifyRelocations
