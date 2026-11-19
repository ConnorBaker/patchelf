import Projection
import Program
import SectionVersionView

namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe

/-- A declared typed projection of the actual complete row is the SAME scalar read.
Only the row bound and declaration lookup are assumed. -/
theorem Schema.readRow_projection (buffer : Buffer) (order : ByteOrder)
    (schema : Schema) (base : Nat) (slot : Slot) (field : FieldSpec)
    (present : locate schema slot = some field)
    (fits : (⟨base⟩ : Span (rowSize schema)).Fits buffer) :
    (((Schema.readRow order schema base).run buffer).value.map
      (fun row => (Schema.lookup schema row slot).getD 0)) =
    ((readNatural order field.width (base+field.offset)).run buffer).value := by
  have bound := locate_bounds schema slot field present
  have fieldFits : (⟨base+field.offset⟩ : Span field.width).Fits buffer := by
    have total : base+rowSize schema ≤ buffer.size := fits
    change base+field.offset+field.width ≤ buffer.size
    omega
  have projected := Schema.lookup_interpret order schema slot field present
    (((⟨base⟩ : Span (rowSize schema)).field buffer fits).getBytes buffer.bytes)
  simp only [Schema.readRow, GrowRead.value_bind]
  rw [GrowRead.readSpan_field _ _ fits, readNatural_field _ _ _ _ fieldFits]
  simp only [Bind.bind, Except.bind, GrowRead.value_pure_instance, Except.map]
  rw [projected]
  simp only [Option.getD_some, Field.read]
  congr 1
  apply congrArg Fin.val
  apply congrArg (scalar order field.width)
  funext i
  simp [Span.field, Field.getBytes, Field.index, Nat.add_assoc]

/-- Actual ELF64 program p_offset projection, with no supplied decoded row. -/
theorem readProgram_offset (buffer : Buffer) (order : ByteOrder) (base : Nat)
    (fits : (⟨base⟩ : Span (rowSize (program .elf64))).Fits buffer) :
    (((readProgram ⟨.elf64,order⟩ base).run buffer).value.map (fun row => row.offset.val)) =
      ((readNatural order 8 (base+8)).run buffer).value := by
  have projection := Schema.readRow_projection buffer order (program .elf64) base
    .offset ⟨8,8⟩ (by decide) fits
  rw [← projection]
  simp only [readProgram, GrowRead.value_bind]
  cases ((Schema.readRow order (program .elf64) base).run buffer).value <;> rfl

/-- Actual ELF64 section row sh_offset projection. -/
theorem readSection_offset (buffer : Buffer) (order : ByteOrder) (base : Nat)
    (fits : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits buffer) :
    (((Schema.readRow order (sectionTable .elf64) base).run buffer).value.map
      (fun row => SectionVersions.field row .offset)) =
      ((readNatural order 8 (base+24)).run buffer).value :=
  Schema.readRow_projection buffer order (sectionTable .elf64) base .offset ⟨24,8⟩ (by decide) fits

/-- Actual ELF64 section row sh_size projection. -/
theorem readSection_size (buffer : Buffer) (order : ByteOrder) (base : Nat)
    (fits : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits buffer) :
    (((Schema.readRow order (sectionTable .elf64) base).run buffer).value.map
      (fun row => SectionVersions.field row .fileSize)) =
      ((readNatural order 8 (base+32)).run buffer).value :=
  Schema.readRow_projection buffer order (sectionTable .elf64) base .fileSize ⟨32,8⟩ (by decide) fits

end ElfDenotation.Growth.FormatSpec
