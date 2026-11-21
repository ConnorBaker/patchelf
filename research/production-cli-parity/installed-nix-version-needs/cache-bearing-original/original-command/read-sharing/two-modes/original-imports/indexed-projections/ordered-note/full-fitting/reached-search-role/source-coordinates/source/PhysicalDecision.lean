import CellDecision
import SourceCoordinate
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
namespace SearchCell
def interval (src : ByteArray) (ws : Words) (area : Span) (i : Nat) (b : ByteArray) : Prop :=
  i+b.size < min area.len (src.size-area.pos) ∧
  window src ws ⟨area.pos+i,b.size+1⟩ = b.push 0 ∧ (StringTable.findNullFrom b 0 0).getD b = b

theorem interval_iff {src ws area p i b} (valid : Licensed src ws [])
    (opened : area.bytes (emit src ws) = p) : interval src ws area i b ↔ (StringTable.mk p).lookup i = some b := by
  subst p
  rw [←reads]
  have size : (area.bytes (emit src ws)).size = min area.len (src.size-area.pos) := by
    simp [Span.bytes]; omega
  have sub (h : i+b.size < min area.len (src.size-area.pos)) :
      (area.bytes (emit src ws)).extract i (i+b.size+1) = window src ws ⟨area.pos+i,b.size+1⟩ := by
    rw [←window_eq valid]
    simp only [Span.bytes,ByteArray.extract_extract]
    congr 1 <;> omega
  constructor
  · rintro ⟨bound,stored,plain⟩
    exact ⟨(sub bound).trans stored,plain⟩
  · rintro ⟨stored,plain⟩
    have sz := congrArg ByteArray.size stored
    simp only [ByteArray.size_extract,ByteArray.size_push,size] at sz
    have bound : i+b.size < min area.len (src.size-area.pos) := by omega
    exact ⟨bound,(sub bound).symm.trans stored,plain⟩

def decideAt (src : ByteArray) (ws : Words) (area : Span) (p : ByteArray) (i : Nat)
    (valid : Licensed src ws []) (opened : area.bytes (emit src ws)=p) (value : Option ByteArray) :
    Decidable ((StringTable.mk p).lookup i = value) :=
  match value with
  | none => inferInstance
  | some b =>
    letI : Decidable (interval src ws area i b) := by unfold interval; infer_instance
    decidable_of_iff _ (interval_iff valid opened)
end SearchCell
#print axioms SearchCell.interval_iff
