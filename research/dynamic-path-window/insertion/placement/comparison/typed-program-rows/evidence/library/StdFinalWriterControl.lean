import StdFinalWriter
namespace ElfDenotation.ScheduleAudit.FinalWriterControl
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument ScheduleMaterialization FinalWriter

def payload (i : Fin 56) : UInt8 := if i.val = 0 then 1 else if i.val = 4 then 6 else 0
def wanted : Schema.Values (program .elf64) := Schema.interpret .little (program .elf64) payload
def header : Assignment 64 := ⟨56,⟨0,by decide⟩,payload⟩
def patch (value : UInt8) : Assignment 64 := ⟨1,⟨0,by decide⟩,fun _ => value⟩

theorem rescued_final : compatible? header [patch 9,patch 1] = true := by
  apply compatible?_iff.mpr
  intro j
  by_cases zero : j.val = 0
  · have atZero : j = ⟨0,by decide⟩ := Fin.ext zero
    subst j
    rfl
  · have miss : ¬(0 ≤ j.val ∧ j.val < 1) := by omega
    have same : header.field.index j = (⟨j.val,lt_trans j.isLt (show header.width < 64 by decide)⟩ : Fin 64) := by
      apply Fin.ext
      exact Nat.zero_add _
    rw [same]
    simp only [lastWrite,List.findSomeRev?,valueAt,patch]
    simp only [miss,↓reduceDIte]
    rfl

theorem earlier_conflict : RowAgreement.agree? header (patch 9) = false := by rfl

theorem final_rejected : compatible? header [patch 1,patch 9] = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have point := compatible?_iff.mp accepted ⟨0,by decide⟩
  exact (by decide : (9 : UInt8) ≠ 1) point

theorem rescued_actual_reader (initial : Bytes 64) :
    ((Schema.readRow .little (program .elf64) 0).run
      (eagerBuffer ([header]++[patch 9,patch 1]) initial)).value =
      .ok wanted := by
  apply rowDemand_readback .little (program .elf64) 0 _ header
    (by
      unfold rowDemand
      have same : (Schema.interpret .little (program .elf64)).symm wanted = payload :=
        Equiv.symm_apply_apply _ _
      rw [same]
      rfl) [header] [patch 9,patch 1] (by simp) (by simp)
    (compatible?_iff.mp rescued_final) initial

theorem final_conflict_all_seeds (initial : Bytes 64) :
    header.field.getBytes (applyAssignments ([header]++[patch 1,patch 9]) initial) ≠ header.value := by
  apply final_conflict header _ ⟨0,by decide⟩ (value:=9) (by rfl) (by decide)

end ElfDenotation.ScheduleAudit.FinalWriterControl
