import ScalarProgramMeaning
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

/-- Encoding the scalar prefix's denoted table, then applying any common suffix, yields
exactly the scalar schedule's whole buffer. Bounds and support here concern the prefix alone. -/
theorem table_of_scalar_prefix (source : Buffer) (order : ByteOrder) (header : HeaderValues .elf64)
    (assignments : List (Nat × Nat)) (scalar typed suffix : List (Assignment source.size))
    (programs : List Program)
    (denotes : programs = scalarProgramRows source order header assignments)
    (resources : ∀ pair ∈ assignments, pair.2 < 2^64 ∧ pair.1+8 ≤ source.size)
    (support : ∀ pair ∈ assignments, header.phoff.val ≤ pair.1 ∧
      pair.1+8 ≤ header.phoff.val+header.phnum.val*56)
    (fieldsEq : assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok scalar)
    (typedEq : rowDemands source.size order (program .elf64) header.phoff.val
      (programs.map (programValuesEquiv .elf64).symm) = .ok typed) :
    eagerBuffer (typed ++ suffix) (fun i => source.byte i.val) =
      eagerBuffer (scalar ++ suffix) (fun i => source.byte i.val) := by
  subst programs
  let seed : Bytes source.size := fun i => source.byte i.val
  suffices equal : applyAssignments typed seed = applyAssignments scalar seed by
    simp only [eagerBuffer_eq,applyAssignments_append]
    change (⟨_, applyAssignments suffix (applyAssignments typed seed)⟩ : Buffer) = _
    rw [equal]
  funext point
  rw [scalarOverlay_eq resources fieldsEq (bytes := seed) (initial := source.byte) (fun _ => rfl)]
  let values := (scalarProgramRows source order header assignments).map (programValuesEquiv .elf64).symm
  have count : values.length = header.phnum.val := by simp [values,scalarProgramRows]
  have prep : rowDemands source.size order (program .elf64) header.phoff.val values = .ok typed := typedEq
  have rel := List.mapM_eq_ok_iff_forall₂.mp prep
  have geom := rows_separate values typed (rel.imp (fun _ _ h => row_fields h))
  have size56 : rowSize (program .elf64) = 56 := rfl
  by_cases inTable : header.phoff.val ≤ point.val ∧ point.val < header.phoff.val+header.phnum.val*56
  · let delta := point.val-header.phoff.val
    let index := delta / 56
    let within : Fin 56 := ⟨delta % 56,Nat.mod_lt _ (by decide)⟩
    have sum : header.phoff.val+index*56+within.val = point.val := by
      dsimp [index,within,delta]
      omega
    have hi : index < values.length := by rw [count]; dsimp [index,delta]; omega
    have left : index < values.zipIdx.length := by simpa using hi
    have right := rel.length_eq ▸ left
    have built := rel.get left right
    simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add] at built
    have agree := geom.1.imp (fun a => disjoint_agree _ _ a)
    have eqWire := wireDemand_byte (show wireDemand source.size _ _ _ = .ok typed[index] from built)
      (List.getElem_mem right) agree seed within
    rw [eagerBuffer_eq] at eqWire
    change (⟨source.size,applyAssignments typed seed⟩ : Buffer).byte (header.phoff.val+index*56+within.val) = (Schema.interpret order (program .elf64)).symm values[index] within at eqWire
    rw [sum] at eqWire
    simp only [Buffer.byte,point.isLt,↓reduceDIte] at eqWire
    refine eqWire.trans ?_
    apply Eq.trans _ (congrArg (scalarOverlay order assignments source.byte) sum)
    simp only [values,List.getElem_map]
    have law := scalar_programs_wire source order header assignments index
      (by simpa only [values,List.length_map] using hi) within
    simpa only [programInterpret,Equiv.symm_trans_apply] using law
  · rw [RowAgreement.protected_byte typed seed point]
    · symm
      apply scalarOverlay_at _ rfl
      intro pair mem i h
      have bound := support pair mem
      have := i.isLt
      omega
    · intro w mem j h
      have addr := congrArg Fin.val h
      have bound := (geom.2 w mem)
      simp only [count,size56] at bound
      dsimp [Field.index] at addr
      have := j.isLt
      omega
end ElfDenotation.GapInsertion
