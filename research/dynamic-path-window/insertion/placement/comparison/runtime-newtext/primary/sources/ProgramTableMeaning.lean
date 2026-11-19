import RoleFacts
import WPSuccess
set_option experimental.vcgen true
namespace ElfDenotation.ProgramTableMeaning
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
open Std.WP Lean.Order

/-- The fields denoted by a row's bytes in this file, in the selected byte order. -/
def row (file : Buffer) (order : ByteOrder) (off : Nat) : Program :=
  programInterpret ⟨.elf64,order⟩ (fun i => file.byte (off+i.val))

theorem read_row (fits : off + 56 ≤ file.size) :
    ((readProgram ⟨.elf64,order⟩ off).run file).value = .ok (row file order off) := by
  have bound : (⟨off⟩ : Span (rowSize (program .elf64))).Fits file := fits
  simp only [readProgram, Schema.readRow, GrowRead.value_bind]
  simp only [GrowRead.readSpan, bound,
    ↓reduceIte, Bind.bind, Except.bind, GrowRead.value_pure_instance]
  simp only [row, programInterpret, Equiv.trans_apply]

/-- The whole reader computes the row interpretation at each selected coordinate. -/
theorem read_table (file : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (fits : h.phoff.val+h.phnum.val*56 ≤ file.size) :
    readPrograms file order h = .ok ((List.range h.phnum.val).map fun i =>
      row file order (h.phoff.val+i*56)) := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro i hi hj
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  apply read_row
  simp only [List.length_range] at hi
  change h.phoff.val + i*56 + 56 ≤ file.size
  omega

theorem runtime_table_fits (selected : runtimeHeader file = .ok (order,h)) :
    h.phoff.val+h.phnum.val*56 ≤ file.size := by
  have spec : Std.WP.Triple (runtimeHeader file) True
      (fun pair => headerProfile file.size pair.2 = true) (fun _ => True) := by
    vcgen [runtimeHeader, require]
    assumption
  have facts := spec.post_of_ok trivial selected
  simp only [headerProfile, Bool.and_eq_true, decide_eq_true_eq] at facts
  exact facts.2

/-- The same header that selects the table supplies its complete byte bound. -/
theorem runtime_table (selected : runtimeHeader file = .ok (order,h)) :
    readPrograms file order h = .ok ((List.range h.phnum.val).map fun i =>
      row file order (h.phoff.val+i*56)) :=
  read_table file order h (runtime_table_fits selected)

/-- Inverting the schema at every header-selected row recovers exactly these fields. -/
theorem runtime_table_of_wire (selected : runtimeHeader file = .ok (order,h))
    (expected : List Program) (count : h.phnum.val = expected.length)
    (wire : ∀ (i : Nat) (hi : i < expected.length) (j : Fin 56),
      file.byte (h.phoff.val+i*56+j.val) =
        (programInterpret ⟨.elf64,order⟩).symm expected[i] j) :
    readPrograms file order h = .ok expected := by
  rw [runtime_table selected]
  congr 1
  apply List.ext_getElem
  · simp [count]
  · intro i _ hi
    simp only [List.getElem_map, List.getElem_range, row]
    apply (programInterpret ⟨.elf64,order⟩).eq_symm_apply.mp
    exact funext (wire i hi)

end ElfDenotation.ProgramTableMeaning
