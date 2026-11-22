import Patchelf.Elf.MappedPathSet
import Exact
open Patchelf Elf ClassView MappedPathSet

theorem tail_eq_everywhere : mappedTailObjectReads = mappedObjectReads := by
  change hull = mappedObjectReads
  funext ls size objects fields
  exact (mapped_eq_hull ls size objects fields).symm

theorem protection_exact : tailObjectProtectionAt = objectProtectionAt := by
  unfold tailObjectProtectionAt objectProtectionAt
  rw [tail_eq_everywhere]
