import Patchelf.Elf.ClassDynamicRows
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace ForcePoolComparison
/-- The original generic byte-by-byte decision, without the new local shortcut. -/
def previousDecision (src : ByteArray) (words : Words) (reads : List Span) :
    Decidable (Licensed src words reads) := by
  unfold Licensed
  infer_instance

theorem decision_eq (src : ByteArray) (words : Words) (reads : List Span) :
    previousDecision src words reads = (inferInstance : Decidable (Licensed src words reads)) := Subsingleton.elim _ _

def previousWrite (src : ByteArray) (words : Words) (reads : List Span) : Except String ByteArray := by
  letI := previousDecision src words reads
  exact if Licensed src words reads then .ok (emit src words)
    else .error "dynamic compaction conflicts with an elected source read"

theorem write_eq : previousWrite = DynamicRows.write := by
  funext src words reads
  by_cases h : Licensed src words reads <;>
    simp only [previousWrite, DynamicRows.write, h, if_true, if_false] <;> rfl
end ForcePoolComparison
