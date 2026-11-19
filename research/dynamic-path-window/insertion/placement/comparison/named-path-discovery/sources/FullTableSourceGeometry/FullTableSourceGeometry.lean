import GapHeaderReadback
import NamedPayloadSchedule
namespace ElfDenotation.TypedGapInsertion.FullTableSourceGeometry
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

def clear (h : HeaderValues .elf64) (off width : Nat) : Bool :=
  decide (64 ≤ off ∧ (off+width ≤ h.phoff.val ∨ h.phoff.val+h.phnum.val*56 ≤ off))

theorem subspan (whole : clear h base size = true)
    (within : base ≤ off ∧ off+width ≤ base+size) : clear h off width = true := by
  simp only [clear,decide_eq_true_eq] at whole ⊢
  omega

def geometry? (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro : Program)
    (ri wi li di sym got ss ps : Nat) : Bool :=
  decide (64 ≤ before.image.header.phoff.val) &&
  ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17).all
    (fun p => clear before.image.header p.1 8) &&
  clear before.image.header (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
    (requestedDynamicSize before mode path) &&
  clear before.image.header (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path)

theorem numeric_schedule
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : geometry? reuse source before mode path rx rw relro ri wi li di sym got ss ps = true) :
    ∃ writes, scheduleWithReuse reuse source before mode path = .ok writes ∧
      64 ≤ before.image.header.phoff.val ∧
      ∀ w ∈ writes.suffix, 64 ≤ w.field.offset ∧
        (w.field.offset+w.width ≤ before.image.header.phoff.val ∨
          before.image.header.phoff.val+before.image.header.phnum.val*56 ≤ w.field.offset) := by
  obtain ⟨prep,_,comp,_,writes,programs,post,rows,pool,scheduled,_,_,suffixEq,rowsEq,poolEq,postEq⟩ :=
    payload_schedule c
  simp only [geometry?,Bool.and_eq_true,decide_eq_true_eq] at geometry
  obtain ⟨⟨⟨afterHeader,scalars⟩,dynamicClear⟩,poolClear⟩ := geometry
  have poolSize : prep.val.pool.bytes.size = requestedPoolSize before mode path := prep.property.pool_size
  have dynamicSize : comp.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [TerminatedDynamic.wireRows_length,prep.property.count]
    rfl
  have postClear : ∀w∈post, clear before.image.header w.field.offset w.width = true := by
    have related := List.mapM_eq_ok_iff_forall₂.mp postEq
    intro w member
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
    have left : i < ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17).length := by
      rw [related.length_eq]; exact hi
    have observed := related.get left hi
    have separate := List.all_eq_true.mp scalars _ (List.getElem_mem left)
    simp only [List.get_eq_getElem] at observed
    unfold wireDemand at observed
    split at observed
    · have eq := Except.ok.inj observed
      rw [←eq]
      exact separate
    · cases observed
  have rowsClear : ∀w∈rows, clear before.image.header w.field.offset w.width = true := by
    intro w member
    apply subspan (by simpa only [dynamicSize] using dynamicClear)
    have span := (rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp rowsEq).imp
      (fun _ _ h => row_fields h))).2 w member
    have bounds := And.intro span.1 span.2.1
    change _ ≤ _ ∧ _ ≤ _ + comp.wireRows.length*16 at bounds
    rwa [dynamicSize] at bounds
  have poolClear' : clear before.image.header pool.field.offset pool.width = true := by
    unfold wireDemand at poolEq
    split at poolEq <;> cases poolEq
    simpa only [poolSize] using poolClear
  refine ⟨writes,scheduled,afterHeader,?_⟩
  intro w member
  apply of_decide_eq_true
  change clear before.image.header w.field.offset w.width = true
  rw [suffixEq] at member
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with member | member | rfl
  · exact postClear w member
  · exact rowsClear w member
  · exact poolClear'
end ElfDenotation.TypedGapInsertion.FullTableSourceGeometry
