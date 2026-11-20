import WatchedResult
import ReferenceResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WatchedPublication
open FreshPath

theorem original_ok (h : OriginalRoles src before) :
    originalRoles src before = .ok ⟨h⟩ := by
  obtain ⟨m,seen,h⟩ := h
  have ok {α β : Type} {x : Except α β} {a : β} (r : x = .ok a) (msg : String) :
      witness x msg = .ok ⟨a,r⟩ := by cases r; rfl
  unfold originalRoles
  rw [ok seen]
  simp only [needSome,bind,Except.bind,demand,dif_pos h,pure,Except.pure]

theorem exclude_ok {b : UInt8} (width : key.size = 32)
    (valid : Licensed (zeroBytes (encodedFileSize t)) (NixReference.EncodedWords.schedule t) [])
    (cover : NixReference.Covered (zeroBytes (encodedFileSize t)) (NixReference.EncodedWords.schedule t) key []) :
    ∃ proof, exclude t key b = .ok proof := by
  have yes := NixReference.EncodedWords.covered_ok width valid cover
  unfold exclude
  split
  · split <;> first | exact ⟨_,rfl⟩ | exact yes.elim (fun h hh => ⟨⟨h⟩,hh⟩)
  · exact yes.elim (fun h hh => ⟨⟨h⟩,hh⟩)

end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.original_ok
#print axioms Patchelf.Research.WatchedPublication.exclude_ok
