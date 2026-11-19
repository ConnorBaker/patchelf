import NameOnlyRuntimeCore
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2
namespace ElfDenotation.ProgramBytePrefix
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore

/-- The actual named program reader is determined by its 56 physical bytes. -/
theorem program_of_bytes (leftRead : ((readProgram ⟨.elf64,order⟩ oldOffset).run source).value = .ok old)
    (rightRead : ((readProgram ⟨.elf64,order⟩ newOffset).run target).value = .ok fresh)
    (same : ∀ i < 56, source.byte (oldOffset+i) = target.byte (newOffset+i)) : old = fresh := by
  have leftFits : (⟨oldOffset⟩ : Span (rowSize (program .elf64))).Fits source := by
    by_contra no
    simp [readProgram,Schema.readRow,GrowRead.readSpan,no,
      Pure.pure,Bind.bind,Except.bind] at leftRead
  have rightFits : (⟨newOffset⟩ : Span (rowSize (program .elf64))).Fits target := by
    by_contra no
    simp [readProgram,Schema.readRow,GrowRead.readSpan,no,
      Pure.pure,Bind.bind,Except.bind] at rightRead
  have bytes : (fun i : Fin (rowSize (program .elf64)) => source.byte (oldOffset+i.val)) =
      (fun i : Fin (rowSize (program .elf64)) => target.byte (newOffset+i.val)) := by
    funext i
    exact same i.val i.isLt
  simp only [readProgram,Schema.readRow,GrowRead.value_bind] at leftRead rightRead
  simp only [GrowRead.readSpan,leftFits,↓reduceIte,Bind.bind,Except.bind,
    GrowRead.value_pure_instance] at leftRead
  simp only [GrowRead.readSpan,rightFits,↓reduceIte,Bind.bind,Except.bind,
    GrowRead.value_pure_instance] at rightRead
  rw [bytes] at leftRead
  exact Except.ok.inj (leftRead.symm.trans rightRead)

private theorem program_at (read : readPrograms source order h = .ok rows)
    (inside : i < rows.length) :
    ((readProgram ⟨.elf64,order⟩ (h.phoff.val+i*56)).run source).value = .ok rows[i] := by
  have related := List.mapM_eq_ok_iff_forall₂.mp read
  have bound : i < (List.range h.phnum.val).length := by
    rw [related.length_eq]
    exact inside
  have width : rowSize (program .elf64) = 56 := by decide
  simpa only [List.get_eq_getElem,List.getElem_range,width] using related.get bound inside

/-- Different physical PHT offsets/counts are permitted; only the observed prefix is compared. -/
theorem programs_prefix (leftRead : readPrograms source order oldHeader = .ok oldRows)
    (rightRead : readPrograms target order newHeader = .ok newRows)
    (leftCount : count ≤ oldRows.length) (rightCount : count ≤ newRows.length)
    (same : ∀ i < count*56,
      source.byte (oldHeader.phoff.val+i) = target.byte (newHeader.phoff.val+i)) :
    oldRows.take count = newRows.take count := by
  apply List.ext_getElem
  · simp only [List.length_take]
    omega
  · intro i leftBound rightBound
    have oldBound : i < oldRows.length := by simp only [List.length_take] at leftBound; omega
    have newBound : i < newRows.length := by simp only [List.length_take] at rightBound; omega
    simp only [List.getElem_take]
    apply program_of_bytes (program_at leftRead oldBound) (program_at rightRead newBound)
    intro j jBound
    have rowBound : i < count := by simp only [List.length_take] at leftBound; omega
    simpa only [Nat.add_assoc] using same (i*56+j) (by omega)
/-- Truncate by the target's actual count, including zero/one/two-row targets. -/
theorem programs_truncated_prefix (leftRead : readPrograms source order oldHeader = .ok oldRows)
    (rightRead : readPrograms target order newHeader = .ok newRows)
    (leftCount : count ≤ oldRows.length)
    (same : ∀ i < min count newRows.length*56,
      source.byte (oldHeader.phoff.val+i) = target.byte (newHeader.phoff.val+i)) :
    newRows.take count = (oldRows.take count).take newRows.length := by
  have common :=  programs_prefix leftRead rightRead
    (count := min count newRows.length) (by omega) (by omega) same
  have targetTake : newRows.take (min count newRows.length) = newRows.take count := by
    simpa only [List.take_take] using congrArg (List.take count) (show newRows.take newRows.length = newRows from List.take_length)
  rw [targetTake] at common
  simpa only [List.take_take,Nat.min_comm] using common.symm
end ElfDenotation.ProgramBytePrefix
