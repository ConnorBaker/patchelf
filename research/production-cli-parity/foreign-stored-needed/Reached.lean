import Patchelf.CLI.Flags

namespace ForeignStoredReview
open Patchelf.CLI Patchelf.Elf

theorem reached (a : FlagArgs) (nonempty : a.replacements.isEmpty = false)
    (view : ClassView.view src = .ok v)
    (uncached : (v.section src ".note.nixos.ldcache").isOk = false)
    (resources : StoredNeeded.Useful src a.replacements) :
    ∃ dst, replaceForeignNeeded a src = pure dst ∧ StoredNeeded.Effect src dst a.replacements := by
  obtain ⟨dst,run,effect⟩ := NeededReplacement.foreignStored_useful view uncached resources
  exact ⟨dst,by simp [replaceForeignNeeded,nonempty,run,IO.ofExcept],effect⟩

/-- The extra identification read places no new constraint on assignments already
    licensed against the native header. This applies to either ELF class. -/
theorem ident_footprint {header : Nat} (size : 16 ≤ header) :
    StoredNeeded.Licensed src ws (⟨0,16⟩ :: ⟨0,header⟩ :: ss) ↔
    StoredNeeded.Licensed src ws (⟨0,header⟩ :: ss) := by
  constructor
  · intro h
    exact ⟨h.1, fun s hs => h.2 s (List.mem_cons_of_mem _ hs)⟩
  · intro h
    refine ⟨h.1, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | rest
    · have full := h.2 ⟨0,header⟩ List.mem_cons_self
      exact ⟨by simpa using Nat.le_trans size (by simpa using full.1),
        fun w hw j lo hi => full.2 w hw j lo (Nat.lt_of_lt_of_le hi (by simpa using size))⟩
    · exact h.2 s rest

#print axioms ident_footprint
#print axioms reached
#print axioms StoredNeeded.index_encode
#print axioms NeededReplacement.foreignStored_useful
end ForeignStoredReview
