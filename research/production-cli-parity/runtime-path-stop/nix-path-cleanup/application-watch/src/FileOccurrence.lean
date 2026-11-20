import WatchLaw
namespace Patchelf.Research.Apps
open Elf Elf.ClassView

/-- Each returned block has a contiguous physical occurrence in the file. -/
theorem occurrence {hash : ByteArray} (read : readWatch src qs = .ok result)
    (world : (page,blocks) ∈ result) (member : hash ∈ blocks) :
    ∃ span : Span, span.bytes src = hash := by
  unfold readWatch at read
  cases h : elected src qs with
  | error e => simp [h,Functor.map,Except.map] at read
  | ok spans =>
    have eq : sampled src spans = result := by simpa [h,Functor.map,Except.map] using read
    rw [← eq] at world
    obtain ⟨⟨_,areas⟩,_,prod⟩ := List.mem_map.mp world
    simp only [Prod.mk.injEq] at prod
    rw [← prod.2] at member
    obtain ⟨area,_,bytes⟩ := List.mem_map.mp member
    exact ⟨area,bytes⟩

/-- A path edit preserving a selected old block precludes global elimination of its bytes. -/
theorem set_occurrence {hash : ByteArray} (ran : set src qs text force ordinary = .ok out)
    (read : readWatch src qs = .ok result)
    (world : (page,blocks) ∈ result) (member : hash ∈ blocks) :
    ∃ span : Span, span.bytes out = hash := by
  obtain ⟨_,before,_,original,after,_⟩ := emitted ran
  have same := Except.ok.inj (read.symm.trans original)
  exact occurrence (same ▸ after) world member
end Patchelf.Research.Apps
#print axioms Patchelf.Research.Apps.set_occurrence
