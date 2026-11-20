import Patchelf.Elf.NeededReplacement
open Patchelf.Elf
open NeededReplacement StoredNeeded
local instance : LawfulBEq ByteArray where
  eq_of_beq := by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg ByteArray.mk (eq_of_beq (α := Array UInt8) h)
  rfl := by rintro ⟨x⟩; change (x == x) = true; simp

theorem effectivePairs_iff {old wanted : ByteArray} {opts : List Names} {names : List ByteArray} :
    (old,wanted) ∈ effectivePairs opts names ↔
      old ∈ names ∧ opts.reverse.lookup old = some wanted ∧ old != wanted := by
  simp only [effectivePairs, List.mem_filterMap, Option.bind_eq_bind,
    Option.bind_eq_some_iff, List.mem_eraseDups]
  constructor
  · rintro ⟨n, h, v, hv, u, hu, hp⟩
    cases hp
    exact ⟨h, hv, by simpa [guard] using hu⟩
  · rintro ⟨h, hv, hd⟩
    exact ⟨old, h, wanted, hv, (), by simp [guard,hd], rfl⟩

#print axioms effectivePairs_iff
