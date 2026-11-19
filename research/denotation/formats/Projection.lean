import Rows
namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe

theorem locate_bounds (schema : Schema) (slot : Slot) (field : FieldSpec)
    (present : locate schema slot = some field) : field.offset+field.width ≤ rowSize schema := by
  induction schema generalizing field with
  | nil => cases present
  | cons entry rest ih =>
    rcases entry with ⟨label,width⟩
    simp only [locate] at present
    split at present
    next same =>
      cases present
      simp [rowSize]
    next different =>
      cases found : locate rest slot with
      | none => simp [found] at present
      | some tail =>
        simp only [found,Option.map_some] at present
        cases present
        have := ih tail found
        simp only [rowSize,List.map_cons,List.sum_cons] at *
        omega

namespace Schema
/-- The scalar slice observed by a named field is a projection of the SAME
    whole-row interpretation. This does not run the whole-row reader. -/
theorem lookup_interpret (order : ByteOrder) (schema : Schema) (slot : Slot)
    (field : FieldSpec) (present : locate schema slot = some field)
    (bytes : Fin (rowSize schema) → UInt8) :
    lookup schema (interpret order schema bytes) slot =
      some ((scalar order field.width (fun i => bytes ⟨field.offset+i.val, by
        have bound := locate_bounds schema slot field present
        have := i.isLt
        omega⟩)).val) := by
  induction schema generalizing field with
  | nil => cases present
  | cons entry rest ih =>
    rcases entry with ⟨label,width⟩
    simp only [locate] at present
    split at present
    next same =>
      have equal : label = slot := by simpa using same
      cases present
      simp only [lookup,ite_eq_left equal,interpret_head]
      simp only [Nat.zero_add]
    next different =>
      have unequal : label ≠ slot := by simpa using different
      cases found : locate rest slot with
      | none => simp [found] at present
      | some tail =>
        simp only [found,Option.map_some] at present
        cases present
        simp only [lookup,ite_eq_right unequal,interpret_tail]
        rw [ih tail found]
        congr 2
        apply congrArg (scalar order tail.width)
        funext i
        congr 1
        apply Fin.ext
        simp [Nat.add_assoc]

theorem readField_emitRow (format : Format) (schema : Schema) (source : Buffer)
    (values : Values schema) (slot : Slot) (field : FieldSpec)
    (present : locate schema slot = some field) (observed : Nat)
    (meaning : lookup schema values slot = some observed) :
    ((readField format schema slot source.size).run
      (emitRow format.order schema source values)).value = .ok observed := by
  have bound := locate_bounds schema slot field present
  have fits : (⟨source.size+field.offset⟩ : Span field.width).Fits
      (emitRow format.order schema source values) := by
    simp only [Span.Fits,emitRow_size]
    omega
  have projection := lookup_interpret format.order schema slot field present
    ((interpret format.order schema).symm values)
  rw [values_roundtrip,meaning] at projection
  have selected := Option.some.inj projection
  simp only [readField,present,GrowRead.value_bind]
  change ((readNatural format.order field.width (source.size+field.offset)).run
    (emitRow format.order schema source values)).value = _
  rw [readNatural_field _ _ _ _ fits,selected]
  congr 2
  apply congrArg (scalar format.order field.width)
  funext i
  have after : ¬ source.size+(field.offset+i.val) < source.size := by omega
  simp [Span.field,Field.getBytes,Field.index,emitRow,Buffer.appendBytes,
    after,Nat.add_assoc]

end Schema
#print axioms Schema.readField_emitRow
#print axioms Schema.lookup_interpret
end ElfDenotation.Growth.FormatSpec
