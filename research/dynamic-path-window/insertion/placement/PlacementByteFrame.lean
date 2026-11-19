import RootReadbackLaws
namespace ElfDenotation.GapInsertion
open SharedDocument Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

private theorem mapM_member {input : List α} {output : List β} {f : α → Except String β}
    (built : input.mapM f = .ok output) (member : value ∈ output) :
    ∃ item ∈ input, f item = .ok value := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have facts := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp built)
  have bound : i < input.length := by omega
  exact ⟨input[i], List.getElem_mem bound, by simpa using facts.2 i bound hi⟩


/-- Source-value agreement permits overlapping scalar, row and pool writes. -/
theorem schedule_byte_frame (source : Buffer) (order : ByteOrder)
    (assignments : List (Nat×Nat)) (fields rows : List (Assignment source.size))
    (pool : Assignment source.size) (schema : Schema) (values : List (Schema.Values schema))
    (resources : ∀ pair ∈ assignments, pair.2 < 2^64 ∧ pair.1+8 ≤ source.size)
    (fieldsEq : assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok fields)
    (rowsEq : rowDemands source.size order schema dynamicOff values = .ok rows)
    (poolEq : wireDemand source.size poolOff poolSize poolBytes = .ok pool)
    (kept : Nat → Bool)
    (scalarBytes : ∀ pair ∈ assignments, ∀ i : Fin 8, kept (pair.1+i.val) = true →
      (scalar64 order).symm (UInt64.ofNat pair.2) i = source.byte (pair.1+i.val))
    (rowBytes : ∀ pair ∈ values.zipIdx, ∀ i : Fin (rowSize schema),
      kept (dynamicOff+pair.2*rowSize schema+i.val) = true →
      (Schema.interpret order schema).symm pair.1 i = source.byte (dynamicOff+pair.2*rowSize schema+i.val))
    (poolAgreement : ∀ i : Fin poolSize, kept (poolOff+i.val) = true → poolBytes i = source.byte (poolOff+i.val))
    (inside : point < source.size) (elected : kept point = true) :
    (eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)).byte point = source.byte point := by
  rw [eagerBuffer_eq]
  suffices frame : applyAssignments (fields++rows++[pool]) (fun i => source.byte i.val)
      ⟨point,inside⟩ = source.byte point by
    simpa only [Buffer.byte,inside,↓reduceDIte] using frame
  apply RowAgreement.protected_byte
  intro write member j atPoint
  have index := congrArg Fin.val atPoint
  dsimp only [Field.index] at index
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (member | member) | same
  · obtain ⟨⟨off,value⟩,sourceMember,built⟩ := mapM_member fieldsEq member
    have bounds := resources (off,value) sourceMember
    simp only [require,bounds.1,Bind.bind,Except.bind,wireDemand,bounds.2,↓reduceDIte] at built
    cases built
    have hit := scalarBytes (off,value) sourceMember j (by simpa only [index] using elected)
    simpa only [index] using hit
  · have frame := rowDemands_preserves (source := source) (kept := kept) rowsEq
      (fun pair member i _ elected => rowBytes pair member i elected)
    have hit := frame write member j (by simpa only [index] using inside)
      (by simpa only [SourceByteFrame.required,Bool.not_true,Bool.false_or,index] using elected)
    simpa only [index] using hit
  · subst write
    unfold wireDemand at poolEq
    split at poolEq
    · cases poolEq
      change poolOff+j.val = point at index
      simpa only [index] using poolAgreement j (by simpa only [index] using elected)
    · cases poolEq
end ElfDenotation.GapInsertion
