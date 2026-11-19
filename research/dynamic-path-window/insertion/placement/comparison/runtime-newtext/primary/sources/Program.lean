import Rows
import LoadMeaning

/- Program-header named fields are a projection of the SAME format schema.
All widths and physical orders come from FormatSpec.program. -/
namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe

structure ProgramFields (cls : Class) where
  kind : Fin (256^4)
  flags : Fin (256^4)
  offset : Word cls
  address : Word cls
  physicalAddress : Word cls
  fileSize : Word cls
  memorySize : Word cls
  alignment : Word cls

def programValuesEquiv (cls : Class) : Schema.Values (program cls) ≃ ProgramFields cls := by
  cases cls
  · exact
      { toFun := fun ⟨kind,offset,address,physical,fileSize,memorySize,flags,alignment,_⟩ =>
          ⟨kind,flags,offset,address,physical,fileSize,memorySize,alignment⟩
        invFun := fun f =>
          ⟨f.kind,f.offset,f.address,f.physicalAddress,f.fileSize,f.memorySize,f.flags,f.alignment,⟨⟩⟩
        left_inv := by rintro ⟨kind,offset,address,physical,fileSize,memorySize,flags,alignment,⟨⟩⟩; rfl
        right_inv := by intro f; cases f; rfl }
  · exact
      { toFun := fun ⟨kind,flags,offset,address,physical,fileSize,memorySize,alignment,_⟩ =>
          ⟨kind,flags,offset,address,physical,fileSize,memorySize,alignment⟩
        invFun := fun f =>
          ⟨f.kind,f.flags,f.offset,f.address,f.physicalAddress,f.fileSize,f.memorySize,f.alignment,⟨⟩⟩
        left_inv := by rintro ⟨kind,flags,offset,address,physical,fileSize,memorySize,alignment,⟨⟩⟩; rfl
        right_inv := by intro f; cases f; rfl }

def programInterpret (format : Format) :
    (Fin (rowSize (program format.cls)) → UInt8) ≃ ProgramFields format.cls :=
  (Schema.interpret format.order (program format.cls)).trans (programValuesEquiv format.cls)

def readProgram (format : Format) (offset : Nat) : GrowRead (ProgramFields format.cls) := do
  let row ← Schema.readRow format.order (program format.cls) offset
  return programValuesEquiv format.cls row

def emitProgram (format : Format) (source : Buffer) (fields : ProgramFields format.cls) : Buffer :=
  Schema.emitRow format.order (program format.cls) source
    ((programValuesEquiv format.cls).symm fields)

theorem readProgram_emitProgram (format : Format) (source : Buffer)
    (fields : ProgramFields format.cls) :
    ((readProgram format source.size).run (emitProgram format source fields)).value =
      .ok fields := by
  simp only [readProgram, GrowRead.value_bind, emitProgram]
  rw [Schema.readRow_emitRow]
  change Except.ok ((programValuesEquiv format.cls)
    ((programValuesEquiv format.cls).symm fields)) = Except.ok fields
  rw [Equiv.apply_symm_apply]

def ProgramFields.loadView (fields : ProgramFields cls) : SegmentView :=
  ⟨fields.offset.val,fields.address.val,fields.fileSize.val,fields.memorySize.val⟩

theorem programInterpret_wire_roundtrip (format : Format)
    (bytes : Fin (rowSize (program format.cls)) → UInt8) :
    (programInterpret format).symm (programInterpret format bytes) = bytes :=
  (programInterpret format).symm_apply_apply bytes

theorem programInterpret_fields_roundtrip (format : Format)
    (fields : ProgramFields format.cls) :
    programInterpret format ((programInterpret format).symm fields) = fields :=
  (programInterpret format).apply_symm_apply fields

#print axioms readProgram_emitProgram
end ElfDenotation.Growth.FormatSpec
