import GapScalarOverlay
import RootReadbackLaws
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

/-- Actual scalar writes remain visible outside the two later payload spans. -/
theorem scalar_schedule_overlay (source : Buffer) (order : ByteOrder)
    (assignments : List (Nat×Nat)) (fields rows : List (Assignment source.size))
    (pool : Assignment source.size) (schema : Schema) (values : List (Schema.Values schema))
    (resources : ∀ pair ∈ assignments, pair.2 < 2^64 ∧ pair.1+8 ≤ source.size)
    (fieldsEq : assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok fields)
    (rowsEq : rowDemands source.size order schema dynamicOff values = .ok rows)
    (poolEq : wireDemand source.size poolOff poolSize poolBytes = .ok pool)
    (inside : point < source.size)
    (dynamicApart : point < dynamicOff ∨ dynamicOff+values.length*rowSize schema ≤ point)
    (poolApart : point < poolOff ∨ poolOff+poolSize ≤ point) :
    (eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)).byte point =
      scalarOverlay order assignments source.byte point := by
  let index : Fin source.size := ⟨point,inside⟩
  have unchanged : applyAssignments (rows++[pool])
      (applyAssignments fields (fun i => source.byte i.val)) index =
      applyAssignments fields (fun i => source.byte i.val) index := by
    apply RowAgreement.protected_byte
    intro write member j atIndex
    have coordinate := congrArg Fin.val atIndex
    dsimp only [Field.index,index] at coordinate
    rcases List.mem_append.mp member with member | member
    · have metadata := (List.mapM_eq_ok_iff_forall₂.mp rowsEq).imp
        (fun _ _ built => row_fields built)
      have span := (rows_separate values rows metadata).2 write member
      have bound := j.isLt
      omega
    · have same := List.mem_singleton.mp member
      subst write
      unfold wireDemand at poolEq
      split at poolEq
      · cases poolEq
        have bound : j.val < poolSize := j.isLt
        change poolOff+j.val=point at coordinate
        omega
      · cases poolEq
  have scalar := scalarOverlay_eq resources fieldsEq
    (bytes := fun i => source.byte i.val) (initial := source.byte) (fun _ => rfl) index
  rw [eagerBuffer_eq]
  simp only [Buffer.byte,inside,↓reduceDIte]
  change applyAssignments ((fields++rows)++[pool]) (fun i => source.byte i.val) index = _
  rw [List.append_assoc,applyAssignments_append,unchanged]
  exact scalar
end ElfDenotation.GapInsertion
