import TracedView
import OSPathFrame
import Inverse
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem source_payload_license (s : Source v src text r ss i) :
    Licensed src (putWords v src r ss i) (payloadSpans v) := by
  obtain ⟨_,_,traced,_⟩ := PrintPath.header_program s.headerSource
  have same := Except.ok.inj (s.viewSource.symm.trans (traced_view traced))
  refine ⟨s.allocation.2.1,fun span mem => s.allocation.2.2 span ?_⟩
  obtain ⟨seg,hs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨member,os⟩ := List.mem_filter.mp hs
  rw [same] at member
  have lo : 0x60000000 ≤ seg.kind := by simpa [osPayload] using (show _ from ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp os).1).1).1))
  have relro : seg.kind ≠ 0x6474e552 := by simpa using (Bool.and_eq_true_iff.mp os).2
  have no : [1,2,0x6474e552].contains seg.kind = false := by simp; omega
  have maps : seg.file ∈ r.head.v.segments.toList.filterMap
      (fun p => if [1,2,0x6474e552].contains p.kind then none else some p.file) :=
    List.mem_filterMap.mpr ⟨seg,member,by simp only [no,Bool.false_eq_true,if_false]⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ maps))
end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_payload_license
