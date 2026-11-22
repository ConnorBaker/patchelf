import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace DynamicStorage

theorem covers (active limit : Nat) (ends : List Nat) :
    dynamicStorageEnd active ends ≤ limit ↔ active ≤ limit ∧ ∀ e ∈ ends, e ≤ limit := by
  simp [dynamicStorageEnd,List.max_le_iff]

/-- ELF64 linked DYNAMIC supplies a complete fixed-width record at each enrolled index. -/
theorem leastAligned (active slots : Nat) (ends : List Nat) :
    Layout.roundUp (dynamicStorageEnd active ends) Layout.dynEntrySize ≤ slots*16 ↔
      active ≤ slots*16 ∧ ∀ e ∈ ends,e ≤ slots*16 := by
  rw [←covers]
  simp only [Layout.roundUp,Layout.dynEntrySize,show (16 : Nat)≠0 by decide,if_false]
  omega

end DynamicStorage
