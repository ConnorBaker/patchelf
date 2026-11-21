import PlainAdmission
import CacheModeUseful
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheFitImage.TwoMode
namespace PlainVersions
theorem live_publishes (h : (admitted force src text dest file).isOk = true) :
    ∃ out, Publishes text dest file src out force ∧ validateBytes out = .ok () ∧ NoteResult src out ∧
      ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force out = .ok out := by
  obtain ⟨v,done⟩ := original_success h
  exact literal_of_source (by rw [done]; rfl)
end PlainVersions
#print axioms PlainVersions.live_publishes
