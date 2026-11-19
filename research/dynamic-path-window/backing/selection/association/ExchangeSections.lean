import NoteSwapRemoval
import HeaderGrowth
import Mathlib.Data.List.Forall2

namespace ElfDenotation.NoteSwapRemoval
open Growth Growth.FormatSpec NameOnly.RuntimeCore ScalarDescriptionProbe

/-- Unchanged coordinates, including the equal-start identity case. -/
theorem exchange_byte_frame (same : a = b ∨
    ((i < a ∨ a+56 ≤ i) ∧ (i < b ∨ b+56 ≤ i))) :
    (exchange source a b).byte i = source.byte i := by
  have coordinate : origin a b i = i := by
    rcases same with rfl | outside
    · unfold origin
      split <;> simp_all
    · unfold origin
      split <;> simp_all <;> omega
  by_cases inside : i < source.size
  · simpa [exchange,Buffer.byte,inside] using congrArg source.byte coordinate
  · simp [exchange,Buffer.byte,inside]

/-- Re-read the SAME complete section rows after a true exchange away from SHT,
or the identity exchange. No supplied target rows or target-success premise. -/
theorem readSections_exchange
    (read : SectionVersions.readSections source order h = .ok rows)
    (apart : a = b ∨
      ((a+56 ≤ h.shoff.val ∨ h.shoff.val+h.shnum.val*64 ≤ a) ∧
       (b+56 ≤ h.shoff.val ∨ h.shoff.val+h.shnum.val*64 ≤ b))) :
    SectionVersions.readSections (exchange source a b) order h = .ok rows := by
  unfold SectionVersions.readSections at read ⊢
  change (do
    require (0 < h.shoff.val && 0 < h.shnum.val && h.shnum.val < 65280 &&
      h.shentsize.val == 64 && 0 < h.shstrndx.val && h.shstrndx.val < h.shnum.val &&
      h.shoff.val+h.shnum.val*64 ≤ source.size && h.shoff.val+h.shnum.val*64 ≤ 2^64)
      "requires bounded ordinary named section table; extended numbering unsupported"
    (List.range h.shnum.val).mapM fun i =>
      ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)).run
        (exchange source a b)).value) = .ok rows
  simp only [require,Bind.bind,Except.bind] at read ⊢
  split at read
  · cases read
  · apply List.mapM_eq_ok_iff_forall₂.mpr
    have relation := List.mapM_eq_ok_iff_forall₂.mp read
    apply List.forall₂_iff_get.mpr
    refine ⟨relation.length_eq, ?_⟩
    intro k hk hr
    have bound : k < h.shnum.val := by simpa using hk
    have observed := relation.get hk hr
    simp only [List.get_eq_getElem, List.getElem_range] at observed ⊢
    have replay := (Schema.readRow order (sectionTable .elf64) (h.shoff.val+k*64)).replay
      source (exchange source a b) _ observed (by rfl) (by
        intro i member
        have within := Schema.readRow_support order (sectionTable .elf64)
          (h.shoff.val+k*64) source i member
        have width : rowSize (sectionTable .elf64) = 64 := by decide
        rw [width] at within
        symm
        apply exchange_byte_frame
        rcases apart with identity | separate
        · exact Or.inl identity
        · exact Or.inr (by omega))
    exact (congrArg Outcome.value replay).trans observed

/-- The actual runtime header survives an equal-start exchange, or rows wholly
past its complete first64-byte support. -/
theorem runtimeHeader_exchange (read : runtimeHeader source = .ok (order,h))
    (apart : a = b ∨ (64 ≤ a ∧ 64 ≤ b)) :
    runtimeHeader (exchange source a b) = .ok (order,h) := by
  apply HeaderGrowth.runtimeHeader_growth read (by rfl)
  intro i hi
  symm
  apply exchange_byte_frame
  rcases apart with identity | separate
  · exact Or.inl identity
  · exact Or.inr (by omega)

/-- Numeric PHT containment discharges the complete SHT frame. The fixed(0,0)
choice remains an identity regardless of where its nominal spans lie. -/
theorem readSections_pht_exchange
    (read : SectionVersions.readSections source order h = .ok rows)
    (bounds : a = b ∨ (h.phoff.val ≤ a ∧ a+56 ≤ h.phoff.val+56*count ∧
      h.phoff.val ≤ b ∧ b+56 ≤ h.phoff.val+56*count))
    (tables : h.phoff.val+56*count ≤ h.shoff.val ∨
      h.shoff.val+h.shnum.val*64 ≤ h.phoff.val) :
    SectionVersions.readSections (exchange source a b) order h = .ok rows := by
  apply readSections_exchange read
  rcases bounds with identity | bounded
  · exact Or.inl identity
  · exact Or.inr (by omega)

end ElfDenotation.NoteSwapRemoval
