import ElectedInclusion
import RoleInclusion
import ElectedPublication
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace CacheFitImage.TwoMode
private theorem attached {o : Option α} (h : o=some x) : o.attach=some ⟨x,h⟩ := by cases h; rfl
theorem keepsElected (force : Bool) (src : ByteArray) (text dest file : String) (roleEvidence version) :
    PresentRoles.Keeps (proveOriginal force src text dest file roleEvidence version)
      (proveElected force src text dest file roleEvidence version) := by
  unfold proveOriginal proveElected
  intro z h
  split at h
  · rename_i pe q valid planned _
    have next := sourceBuild_keeps _ planned
    rw [attached next]
    exact h
  · cases h
theorem keepsElectedPublic (force : Bool) (src : ByteArray) (text dest file : String) :
    PresentRoles.Keeps (SlimPublication.admitted force src text dest file)
      (ElectedPublication.admitted force src text dest file) :=
  fun z h => keepsElected force src text dest file _ _ z (PresentRoles.keepsPublic force src text dest file z h)
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.keepsElectedPublic
