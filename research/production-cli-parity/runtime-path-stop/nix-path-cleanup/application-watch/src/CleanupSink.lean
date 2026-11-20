import WatchTransport
import MappedElection
namespace Patchelf.Research.Apps
open Elf Elf.ClassView Elf.StoredNeeded

def Covered (xs ys : List Span) : Prop :=
  ∀ s ∈ xs, ∃ t ∈ ys, t.pos ≤ s.pos ∧ s.pos+s.len ≤ t.pos+t.len

theorem covered_license (lic : Licensed src ws ys) (inc : Covered xs ys) :
    Licensed src ws xs := by
  refine ⟨lic.1,?_⟩
  intro s hs
  obtain ⟨t,ht,lo,hi⟩ := inc s hs
  obtain ⟨fits,bytes⟩ := lic.2 t ht
  exact ⟨by omega,fun w hw j l r => bytes w hw j (by omega) (by omega)⟩

/-- The writer used at the final cleanup sink, including its caller's fallback. -/
theorem sink_fallback (h : view src = .ok v) (f : identify src = .ok v.format)
    (source : origins src qs = .ok o)
    (geometry : Covered (MappedElection.support src v) reads)
    (watched : Covered (o.flatMap Prod.snd) reads) :
    observe ((DynamicRows.write src ws reads).toOption.getD src) qs = .ok (sampled src o) := by
  by_cases lic : Licensed src ws reads
  · have geo := covered_license lic geometry
    rw [DynamicRows.write_useful lic]
    exact emit_observe h (MappedElection.selectors src ws v f h geo).1
      (MappedElection.program_field v src ws geo) source (covered_license lic watched)
  · simp only [DynamicRows.write,dif_neg lic]
    change observe src qs = _
    rw [observe,source]
    rfl
#print axioms sink_fallback
end Patchelf.Research.Apps
