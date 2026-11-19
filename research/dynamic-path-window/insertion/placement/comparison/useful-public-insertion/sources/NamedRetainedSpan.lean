import NamedPayloadSchedule
import ActualSchedule
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Numeric source extents; no output reader or writer-WP condition. -/
def ApartSpan (a n b m : Nat) : Prop := a+n ≤ b ∨ b+m ≤ a

private theorem wire_fields (built : wireDemand n base size bytes = .ok w) :
    w.field.offset = base ∧ w.width = size := by
  unfold wireDemand at built
  split at built <;> cases built
  exact ⟨rfl,rfl⟩

private theorem rows_outside
    (built : rowDemands n order schema base values = .ok writes)
    (clear : ApartSpan base (values.length*rowSize schema) off width)
    (member : w ∈ writes) (j : Fin w.width) (k : Fin width) :
    w.field.offset+j.val ≠ off+k.val := by
  have span := (rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp built).imp
    (fun _ _ h => row_fields h))).2 w member
  have hj := j.isLt
  have hk := k.isLt
  rcases clear with clear | clear <;> omega

/-- All four actual writer components are framed by their source numeric intervals. -/
theorem schedule_span_frame (writes : ProgramSchedule n) (scalars : List (Nat × Nat))
    (fields dynWrites : List (Assignment n)) (poolWrite : Assignment n)
    (pht : rowDemands n order (program .elf64) phtOff programs = .ok writes.pht)
    (post : scalars.mapM (fun (pos,value) => wireDemand n pos 8
      ((scalar64 order).symm (UInt64.ofNat value))) = .ok fields)
    (rows : rowDemands n order (dynamic .elf64) dynOff values = .ok dynWrites)
    (pool : wireDemand n poolOff poolSize poolBytes = .ok poolWrite)
    (suffix : writes.suffix = fields ++ (dynWrites ++ [poolWrite]))
    (clearPht : ApartSpan phtOff (programs.length*56) off width)
    (clearPost : ∀ pair ∈ scalars, ApartSpan pair.1 8 off width)
    (clearDynamic : ApartSpan dynOff (values.length*16) off width)
    (clearPool : ApartSpan poolOff poolSize off width)
    (fits : off+width ≤ n) (initial : Bytes n) (k : Fin width) :
    (writes.emit ⟨n,initial⟩).byte (off+k.val) = (⟨n,initial⟩ : Buffer).byte (off+k.val) := by
  have inside : off+k.val < n := by have := k.isLt; omega
  rw [ProgramSchedule.emit,eagerBuffer_eq]
  simp only [Buffer.byte,inside,Fin.isLt,↓reduceDIte]
  apply RowAgreement.protected_byte
  intro w member j atPoint
  have point := congrArg Fin.val atPoint
  dsimp only [Field.index] at point
  rw [suffix] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member | member | member | same
  · exact False.elim (rows_outside pht (by simpa [rowSize,program,wordBytes] using clearPht) member j k point)
  · have related := List.mapM_eq_ok_iff_forall₂.mp post
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
    have left : i < scalars.length := by have := related.length_eq; omega
    have built := related.get left hi
    have clear := clearPost scalars[i] (List.getElem_mem left)
    have built' : wireDemand n scalars[i].1 8 ((scalar64 order).symm (UInt64.ofNat scalars[i].2)) = .ok fields[i] := built
    have geometry : fields[i].field.offset = scalars[i].1 ∧ fields[i].width = 8 := wire_fields built'
    have hj := j.isLt
    have hk := k.isLt
    change fields[i].field.offset+j.val = off+k.val at point
    change j.val < fields[i].width at hj
    simp only [geometry.1,geometry.2] at point hj
    rcases clear with clear | clear <;> omega
  · exact False.elim (rows_outside rows (by simpa [rowSize,FormatSpec.dynamic,wordBytes] using clearDynamic) member j k point)
  · subst w
    have fields := wire_fields pool
    have hj := j.isLt
    have hk := k.isLt
    simp only [fields.1,fields.2] at point hj
    rcases clearPool with clear | clearPool <;> omega

/-- Independently source-selected intervals survive the actual constructor. -/
theorem construct_span_frame
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (fits : off+width ≤ source.size)
    (clearPht : ApartSpan before.image.header.phoff.val (before.image.programs.length*56) off width)
    (clearPost : ∀ pair ∈ (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17,
      ApartSpan pair.1 8 off width)
    (clearDynamic : ApartSpan (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
      (requestedDynamicSize before mode path) off width)
    (clearPool : ApartSpan (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) off width) :
    ∃ writes, scheduleWithReuse reuse source before mode path = .ok writes ∧
      constructWithReuse reuse source before mode path = .ok (writes.emit source) ∧
      ∀ k : Fin width, (writes.emit source).byte (off+k.val) = source.byte (off+k.val) := by
  obtain ⟨prep,_,comp,_,writes,programs,post,rows,pool,built,action,phtEq,suffix,rowsEq,poolEq,postEq⟩ :=
    payload_schedule c
  have plen : programs.length = before.image.programs.length := by
    have count := (List.mapM_eq_ok_iff_forall₂.mp action).length_eq
    simpa only [List.length_zipIdx] using count.symm
  have rlen : comp.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [comp.wireRows_length,prep.property.count]; rfl
  have psize : prep.val.pool.bytes.size = requestedPoolSize before mode path := prep.property.pool_size
  refine ⟨writes,built,emit_of_schedule before built,?_⟩
  intro k
  have same := schedule_span_frame writes _ post rows pool phtEq postEq rowsEq poolEq suffix
    (by simpa only [List.length_map,plen] using clearPht) clearPost
    (by simpa only [rlen] using clearDynamic) (by simpa only [psize] using clearPool)
    fits source.bytes k
  exact same
end ElfDenotation.TypedGapInsertion
