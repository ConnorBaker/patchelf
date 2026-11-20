import EncodedPresence
import EncodedAbsence
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

namespace NixReference.EncodedWords
/-- Actual local replacement licenses and the existing reference-cover
invariant suffice for the growing serializer to admit the old hash. -/
theorem covered_ok (width : key.size = 32)
    (license : Licensed (zeroBytes (encodedFileSize t)) (schedule t) [])
    (cover : Covered (zeroBytes (encodedFileSize t)) (schedule t) key []) :
    ∃ h, exclude t key = .ok ⟨h⟩ := by
  have passed : NixReference.qualify (zeroBytes (encodedFileSize t)) (schedule t) key [] = .ok ⟨cover⟩ := by
    unfold NixReference.qualify
    rw [dif_pos cover.old,dif_pos cover.boundary]
    rfl
  unfold exclude
  rw [dif_pos width]
  dsimp only
  rw [dif_pos license,passed]
  exact ⟨_,rfl⟩

theorem live_ok (width : key.size = 32) (pool : Patchelf.Research.FreshPath.region t t.dynstrIdx = .ok s)
    (hit : ∃ i, i ∈ starts s.val.writeContent key) :
    ∃ h, liveInPool t key = .ok ⟨h⟩ := by
  obtain ⟨s,actual⟩ := s
  simp only at hit pool
  have keep := query_true.mpr hit
  unfold liveInPool
  simp only [Patchelf.Research.FreshPath.demand,dif_pos width,pool,keep,dif_pos True.intro,bind,Except.bind,pure,Except.pure]
  exact ⟨(query_iff_infix width).mpr (((query_iff_infix width).mp keep) |>.trans (by rw [← actual]; exact LiveNameInfix.extract_infix ..)),True.intro⟩
end NixReference.EncodedWords
#print axioms NixReference.EncodedWords.covered_ok
#print axioms NixReference.EncodedWords.live_ok
