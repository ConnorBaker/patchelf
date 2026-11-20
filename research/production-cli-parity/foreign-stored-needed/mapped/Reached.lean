import Patchelf.CLI.Flags

namespace ForeignFramedReview
open Patchelf.CLI Patchelf.Elf

theorem reached (a : FlagArgs) (opts : a.replacements.isEmpty = false)
    (clean : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (available : StoredNeeded.Useful src a.replacements frame) :
    ∃ dst, replaceForeignNeeded a src = pure dst ∧ StoredNeeded.Effect src dst a.replacements ∧
      (StoredNeeded.noRuntimeCache dst.size).run dst = .ok ((),frame) := by
  obtain ⟨dst,run,effect,cleanDst⟩ := NeededReplacement.foreignStored_useful clean available
  exact ⟨dst,by simp [replaceForeignNeeded,opts,run,IO.ofExcept],effect,cleanDst⟩

#print axioms reached
#print axioms StoredNeeded.framed_useful
#print axioms StoredNeeded.useful
#print axioms StoredNeeded.Site.choose_eq_chooseImpl
end ForeignFramedReview
