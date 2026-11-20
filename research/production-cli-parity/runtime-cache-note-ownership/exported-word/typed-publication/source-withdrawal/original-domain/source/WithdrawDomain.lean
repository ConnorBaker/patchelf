import FinishDomain
import FrontAdmission
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WatchedPublication

abbrev Original (src : ByteArray) (both : Bool) (text : String) (q : Span) (keys : CacheWord.Keys) :=
  (i : WithdrawInput.Input src both q keys) × FinishDomain src (emit src (i.a.words both)) text q keys

private theorem onSource {a c : ByteArray} (eq : a = c) (x : FinishDomain src c text q keys) :
    ∃ y : FinishDomain src a text q keys, y.grow.source.placement = x.grow.source.placement := by
  cases eq
  exact ⟨x,rfl⟩

theorem Original.useful (s : Original src both text q keys) (b : UInt8) :
    ∃ result, withdraw src both text q keys b = .ok result ∧ result.2.2.2.path.placed = s.2.grow.source.placement := by
  obtain ⟨⟨p,⟨transport⟩⟩,watched,ws,note,overlap,keysRead,⟨⟨old,sourceRead,prepared⟩,notes⟩⟩ := s.1.admits
  obtain ⟨fit,model⟩ := onSource (congrArg (emit src) ws) s.2
  have before : Apps.observe src [q] = .ok (Apps.sampled src p.areas) := by rw [Apps.observe,p.read]; rfl
  obtain ⟨effect,he,placed⟩ := fit.useful (excluded := b) before (transport.trans before) prepared
  unfold withdraw
  simp only [watched,note,overlap,need,if_true,keysRead,notes,FreshPath.ok_next,he]
  exact ⟨_,rfl,placed.trans model⟩

theorem Original.public (s : Original src both text q keys) (b : UInt8) :
    let policy := if both then "reclassify" else "withdraw"
    ∃ result, withdraw src both text q keys b = .ok result ∧
      output src policy text q keys b = .ok (encodeBody result.2.2.2.path.placed) ∧
      ∀ dest, publish src policy text q keys b dest = IO.FS.writeBinFile dest (encodeBody result.2.2.2.path.placed) := by
  obtain ⟨result,hit,_⟩ := Original.useful s b
  exact ⟨result,hit,(withdraw_read (dest := "") hit).1,fun dest => (withdraw_read (dest := dest) hit).2⟩
end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.Original.public
