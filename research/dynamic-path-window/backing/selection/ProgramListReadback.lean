import BackingMapping
import Mathlib.Data.List.Forall2

namespace ElfDenotation.BackingMapping
open Growth Growth.FormatSpec NameOnly.RuntimeCore ScalarDescriptionProbe

/-- Compose per-index ACTUAL emitted row reads into the SAME readPrograms.
Source success supplies cardinality; row-read premises remain explicit, rather
than being misclassified as independent source usefulness. -/
theorem readPrograms_of_rows (source target : Buffer) (order : ByteOrder)
    (h : HeaderValues .elf64) (rows : List Program) (w : Program) (sink : Nat)
    (sourceRead : readPrograms source order h = .ok rows)
    (rowReads : ∀ (i : Nat) (hi : i < rows.length),
      ((readProgram ⟨.elf64,order⟩ (h.phoff.val+i*56)).run target).value =
        .ok ((programs rows w sink)[i]'(by simpa [programs] using hi))) :
    readPrograms target order h = .ok (programs rows w sink) := by
  have sourceRows := List.mapM_eq_ok_iff_forall₂.mp sourceRead
  have count : h.phnum.val = rows.length := by
    simpa using sourceRows.length_eq
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [count,programs], ?_⟩
  intro i hi hj
  have inside : i < rows.length := by simpa only [List.length_range,count] using hi
  have stride : rowSize (program .elf64) = 56 := by decide
  simpa only [List.get_eq_getElem,List.getElem_range,stride] using rowReads i inside

end ElfDenotation.BackingMapping
