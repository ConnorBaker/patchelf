import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
example (m : OccurrenceMaterials) :
    (m.entries.map (·.toPathIndex)).size = (m.entries.map (·.goal)).size ∧
    (m.entries.map (·.goal)).size = (m.entries.map (·.origin)).size := by simp
