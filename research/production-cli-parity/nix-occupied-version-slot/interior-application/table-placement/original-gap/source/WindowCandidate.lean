import GapChoice
import FillProof
import KeptPrograms
open Patchelf Patchelf.CLI Patchelf.Elf Encoder FileTrailer
namespace FixedOrigin

theorem GapResources.accepted (q : GapResources src e t r)
    (initial : pathProgramPayloads (encodeBody t) t = .ok ps)
    (header : FillGeometry t r.start (r.stop-r.start))
    (programs : Payload.ClearPrograms t r.start (r.stop-r.start)) :
    ChoiceMeaning src e ps (encodeBody t) := by
  obtain ⟨out,restore,fit,value,shape⟩ := q.reopens
  have stop : r.start + (r.stop-r.start) = r.stop := Nat.add_sub_of_le q.ordered
  have srcFit : r.start + (r.stop-r.start) ≤ src.size := by rw [stop]; exact q.oldFit
  have destFit : r.start + (r.stop-r.start) ≤ encodedFileSize t := by rw [stop]; exact q.clear.1
  have bodyFit : r.start + (r.stop-r.start) ≤ (encodeBody t).size := by simpa only [encodeBody_size_eq] using destFit
  refine ⟨out,⟨t,q.model.valid⟩,restore,?_,?_,?_⟩
  · rcases shape with rfl|rfl
    · exact q.model.reopen.1
    · exact parse_after_fill src t _ _ q.model.valid q.model.pre srcFit destFit header
  · rcases shape with rfl|rfl
    · exact initial
    · exact (Payload.filled src (encodeBody t) t _ _ srcFit bodyFit programs).trans initial
  · intro s hs
    unfold gaps at hs
    rw [q.single] at hs
    obtain rfl : s=r := by simpa using hs
    exact ⟨fit,value⟩

end FixedOrigin
#print axioms FixedOrigin.GapResources.accepted
