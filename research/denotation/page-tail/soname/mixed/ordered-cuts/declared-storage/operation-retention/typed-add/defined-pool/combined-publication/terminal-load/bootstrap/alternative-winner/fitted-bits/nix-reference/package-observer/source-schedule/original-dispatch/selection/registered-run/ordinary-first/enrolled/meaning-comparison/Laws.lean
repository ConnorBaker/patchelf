import FrozenMeaning
import Meaning
open Patchelf Elf ClassView CLI
theorem checker_exact (raw : ByteArray) : PackageSet.observe raw = FrozenSet.observe raw := rfl
theorem independent_iff : PackageSet.Denotes src out raw ↔ FrozenSet.Denotes src out raw := by
  rw [← PackageSet.observed, ← FrozenSet.observed, checker_exact]
#print axioms checker_exact
#print axioms independent_iff
