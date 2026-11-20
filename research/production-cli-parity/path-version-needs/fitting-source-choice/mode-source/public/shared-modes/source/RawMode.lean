import ModePublication
import ReferenceCover

open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded NeededReplacement
namespace NixReference

/-- A surviving source occurrence or any complete window touched by an assignment. -/
def possibleStarts (src key : ByteArray) (ws : Words) := starts src key ++ halo ws

theorem scheduled_hit (valid : Licensed src ws reads) :
    query (emit src ws) key = true ↔
      ∃ p ∈ possibleStarts src key ws, p+32 ≤ src.size ∧ poolCells src ws ⟨p,32⟩ = key := by
  have base : Licensed src ws [] := ⟨valid.1, by simp⟩
  constructor
  · intro h
    obtain ⟨p,hp⟩ := query_true.mp h
    obtain ⟨fit,hit⟩ := mem_starts.mp hp
    have fit' : p+32 ≤ src.size := by simpa using fit
    have eq := poolCells_emitted (s := ⟨p,32⟩) base fit'
    refine ⟨p,?_,fit',eq.symm.trans hit⟩
    by_cases near : p ∈ halo ws
    · exact List.mem_append_right _ near
    · exact List.mem_append_left _ (mem_starts.mpr ⟨fit',(untouched base fit' near).symm.trans hit⟩)
  · rintro ⟨p,_,fit,hit⟩
    exact query_true.mpr ⟨p,mem_starts.mpr ⟨by simpa using fit,
      (poolCells_emitted (s := ⟨p,32⟩) base fit).trans hit⟩⟩

structure Request where
  key : ByteArray
  before : Bool
  after : Bool

def nearHit (src : ByteArray) (ws : Words) (key : ByteArray) (offsets : List Nat) : Bool :=
  offsets.any fun p => decide (p+32 ≤ src.size) && (poolCells src ws ⟨p,32⟩ == key)

def scheduled (src : ByteArray) (ws : Words) (key : ByteArray) : Bool :=
  nearHit src ws key (possibleStarts src key ws)

theorem scheduled_eq (valid : Licensed src ws reads) :
    scheduled src ws key = query (emit src ws) key := by
  apply Bool.eq_iff_iff.mpr
  rw [scheduled_hit valid]
  simp [scheduled, nearHit, byteArrayLawfulBEq]

def Observes (src out : ByteArray) (requests : List Request) : Prop :=
  ∀ r ∈ requests, query src r.key = r.before ∧ query out r.key = r.after

def resources (src : ByteArray) (ws : Words) (requests : List Request) : Bool :=
  requests.all fun r =>
    let old := starts src r.key
    r.key.size == 32 && (!old.isEmpty) == r.before &&
      nearHit src ws r.key (old ++ halo ws) == r.after

theorem resources_iff (valid : Licensed src ws reads) :
    resources src ws rs = true ↔ (∀ r ∈ rs, r.key.size = 32) ∧ Observes src (emit src ws) rs := by
  change (rs.all fun r => r.key.size == 32 && query src r.key == r.before &&
    scheduled src ws r.key == r.after) = true ↔ _
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, scheduled_eq valid, Observes]
  grind

end NixReference

namespace OriginalComparison.ForceCLI
open NixReference

def observedCommand (src : ByteArray) (text dest file : String) (rs : List NixReference.Request) (force : Bool := true) :
    Except String ((f : FileSource src text.toUTF8 dest force) × PLift
      (Publishes text dest file src (emit src f.plan.words) force ∧ Observes src (emit src f.plan.words) rs)) := do
  let ⟨f,⟨pub⟩⟩ ← originalCommand src text dest file force
  if h : resources src f.plan.words rs then
    return ⟨f,⟨pub,((resources_iff f.plan.license).mp h).2⟩⟩
  else throw "registered raw reference observation differs"

theorem no_queries (src : ByteArray) (text dest file : String) (force : Bool := true) :
    (observedCommand src text dest file [] force).map (·.1) = (originalCommand src text dest file force).map (·.1) := by
  unfold observedCommand
  cases originalCommand src text dest file force <;> rfl
end OriginalComparison.ForceCLI

#print axioms NixReference.resources_iff
#print axioms OriginalComparison.ForceCLI.observedCommand
#print axioms OriginalComparison.ForceCLI.no_queries
