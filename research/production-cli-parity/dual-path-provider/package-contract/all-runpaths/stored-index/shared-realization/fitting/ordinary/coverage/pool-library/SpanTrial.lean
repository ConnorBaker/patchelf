import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace SpanTrial
def decideAt (src : ByteArray) (ws : Words) (reads : List Span) : Decidable (Licensed src ws reads) := by
  unfold Licensed
  letI (s : Span) (w : Span × ByteArray) : Decidable (∀ j : Fin w.2.size,
      s.pos ≤ w.1.pos+j → w.1.pos+j < s.pos+s.len → src[w.1.pos+j]? = some w.2[j.val]) :=
    if h : !(Span.mk w.1.pos w.2.size).overlaps s then
      isTrue fun j lo hi => by have := j.isLt; simp [Span.overlaps, -ByteArray.size_eq_zero_iff] at h; omega
    else inferInstance
  infer_instance

def write (src : ByteArray) (ws : Words) (reads : List Span) : Except String ByteArray := by
  letI := decideAt src ws reads
  exact if Licensed src ws reads then .ok (emit src ws) else .error "dynamic compaction conflicts with an elected source read"

theorem write_eq : write = DynamicRows.write := by
  funext src ws reads
  by_cases h : Licensed src ws reads <;> simp only [write,DynamicRows.write,h,if_true,if_false] <;> rfl
end SpanTrial
