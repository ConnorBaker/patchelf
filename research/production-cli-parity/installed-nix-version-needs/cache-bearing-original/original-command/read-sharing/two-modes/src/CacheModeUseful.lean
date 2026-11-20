import CacheModeQualified
open Patchelf.Elf ClassView ResolutionCache.Phases
namespace CacheFitImage.TwoMode

theorem literal_of_source (useful : (originalSet force src text dest file).isOk = true) :
    ∃ out, Publishes text dest file src out force ∧ validateBytes out = .ok () ∧ NoteResult src out ∧
      ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force out = .ok out := by
  cases h : originalSet force src text dest file with
  | error _ => simp [h, Except.isOk, Except.toBool] at useful
  | ok w => exact ⟨w.val,w.property⟩

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.literal_of_source
