import ProgramTableMeaning
namespace ElfDenotation.ProgramTableMeaning
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore

theorem wire_of_runtime_table (selected : runtimeHeader file = .ok (order,h))
    (observed : readPrograms file order h = .ok expected) (i : Nat) (hi : i < expected.length)
    (j : Fin 56) : (programInterpret ⟨.elf64,order⟩).symm expected[i] j =
      file.byte (h.phoff.val+i*56+j.val) := by
  rw [runtime_table selected] at observed
  cases Except.ok.inj observed
  simp only [List.getElem_map, List.getElem_range, row, Equiv.symm_apply_apply]

end ElfDenotation.ProgramTableMeaning
