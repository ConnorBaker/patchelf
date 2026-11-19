import DynamicPrefixTransport
import DynamicSourceFacts
import FixedRootRemoval
namespace ElfDenotation.FixedRootRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction ScheduleAudit ScheduleMaterialization

theorem emit_byte (source : Buffer) (base size : Nat) (fit : base+(size-16) ≤ source.size)
    (i : Fin (size-16)) :
    (emit source base size fit).byte (base+i.val) = source.byte (base+16+i.val) := by
  have inside : base ≤ base+i.val ∧ base+i.val < base+(size-16) := by have := i.isLt; omega
  have bound : base+i.val < source.size := by omega
  rw [emit,eagerBuffer_eq]
  simp [Buffer.byte,applyAssignments,Assignment.apply,Field.putBytes,inside,bound]

private theorem row_of_bytes (file : Buffer) (order : ByteOrder) (schema : Schema)
    (base : Nat) (row : Schema.Values schema) (fit : base+rowSize schema ≤ file.size)
    (wire : ∀ i : Fin (rowSize schema), file.byte (base+i.val) = (Schema.interpret order schema).symm row i) :
    ((Schema.readRow order schema base).run file).value = .ok row := by
  have bound : (⟨base⟩ : Span (rowSize schema)).Fits file := fit
  simp only [Schema.readRow,GrowRead.value_bind_def,GrowRead.readSpan,bound,↓reduceIte,
    Bind.bind,Except.bind,GrowRead.value_pure_instance]
  change Except.ok (Schema.interpret order schema (fun i => file.byte (base+i.val))) = _
  rw [show (fun i => file.byte (base+i.val)) = (Schema.interpret order schema).symm row from funext wire,
    Schema.values_roundtrip]

/-- The SAME actual bounded first-NULL decoder reads the surviving tail at the fixed root. -/
theorem emit_dynamic (before : DirectBoundary.Boundary source) (head : NameOnly.RuntimeCore.Dynamic) (tail : List NameOnly.RuntimeCore.Dynamic)
    (rows : before.image.dynamic.rows = head::tail)
    (extent : before.image.layout.program.fileSize.val = (tail.length+2)*16)
    (fit : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤ source.size)
    (fuel : Nat) (enough : tail.length < fuel) :
    dynamicPrefix (emit source before.image.layout.program.offset.val before.image.layout.program.fileSize.val (by omega))
      before.image.order before.image.layout.program.offset.val fuel = .ok tail := by
  obtain ⟨_,walked⟩ := source_dynamic_prefix before
  have nonzero := dynamicPrefix_nonzero walked
  obtain ⟨_,stop,zero,stopRead⟩ := source_dynamic_terminal before
  apply dynamicPrefix_of_rows tail (fun r member => nonzero r (by rw [rows]; simp [member])) enough
  · intro i
    apply row_of_bytes
    · simp only [emit_size]; change _+i.val*16+16 ≤ source.size; have := i.isLt; omega
    · intro j
      have hj : j.val < 16 := j.isLt
      have hi : i.val*16+j.val < before.image.layout.program.fileSize.val-16 := by have := i.isLt; omega
      have copied := emit_byte source before.image.layout.program.offset.val before.image.layout.program.fileSize.val (by omega) ⟨i.val*16+j.val,hi⟩
      have old := source_dynamic_wire before (i.val+1) (by simpa only [rows,List.length_cons,Nat.add_lt_add_iff_right] using i.isLt) j
      simp only [rows,List.getElem_cons_succ,show rowSize (dynamic .elf64) = 16 from rfl] at old
      calc
        _ = source.byte (before.image.layout.program.offset.val+16+(i.val*16+j.val)) := by
          simpa only [Fin.val_mk,Nat.add_assoc] using copied
        _ = _ := by simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old.symm
  · exact zero
  · apply row_of_bytes
    · simp only [emit_size]; change _+tail.length*16+16 ≤ source.size; omega
    · intro j
      have hj : j.val < 16 := j.isLt
      have inside : tail.length*16+j.val < before.image.layout.program.fileSize.val-16 := by omega
      have copied := emit_byte source before.image.layout.program.offset.val before.image.layout.program.fileSize.val (by omega) ⟨tail.length*16+j.val,inside⟩
      have old := (source_row_wire source _ _ _ _ stopRead).2 j
      simp only [rows,List.length_cons] at old
      calc
        _ = source.byte (before.image.layout.program.offset.val+16+(tail.length*16+j.val)) := by
          simpa only [Fin.val_mk,Nat.add_assoc] using copied
        _ = _ := by simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old.symm
end ElfDenotation.FixedRootRemoval
