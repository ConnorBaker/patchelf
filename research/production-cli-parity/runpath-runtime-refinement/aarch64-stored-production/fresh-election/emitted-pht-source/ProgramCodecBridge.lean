import ClassScalarRead
import ActualEncodedPHT
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.Layout
namespace Patchelf.Elf.AllocationGeometry
private theorem data_get (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := rfl

def programWord (p : ProgramHeader) : Slot → Nat
  | .kind => p.type.raw.toNat | .flags => p.flags.toNat
  | .offset => p.offset.val.toUInt64.toNat | .address => p.vaddr.val.toUInt64.toNat
  | .physicalAddress => p.paddr.val.toUInt64.toNat | .fileSize => p.filesz.val.toUInt64.toNat
  | .memorySize => p.memsz.val.toUInt64.toNat | .alignment => p.align.val.toUInt64.toNat
  | _ => 0

/-- The actual class-indexed reader of an existing schema's emitted row.
Natural coordinates are explicitly reduced to the wire's UInt64. -/
theorem program_field (p : ProgramHeader) (slot : Slot) :
    Format.field ⟨true,false⟩ p.write (Format.program ⟨true,false⟩) 0 slot = programWord p slot := by
  cases slot <;> first | rfl | skip
  case kind =>
    change Format.read ⟨true,false⟩ p.write 0 4 = p.type.raw.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u32 p.type.raw
  case flags =>
    change Format.read ⟨true,false⟩ p.write 4 4 = p.flags.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u32 p.flags
  case offset =>
    change Format.read ⟨true,false⟩ p.write 8 8 = p.offset.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.offset.val.toUInt64
  case address =>
    change Format.read ⟨true,false⟩ p.write 16 8 = p.vaddr.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.vaddr.val.toUInt64
  case physicalAddress =>
    change Format.read ⟨true,false⟩ p.write 24 8 = p.paddr.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.paddr.val.toUInt64
  case fileSize =>
    change Format.read ⟨true,false⟩ p.write 32 8 = p.filesz.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.filesz.val.toUInt64
  case memorySize =>
    change Format.read ⟨true,false⟩ p.write 40 8 = p.memsz.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.memsz.val.toUInt64
  case alignment =>
    change Format.read ⟨true,false⟩ p.write 48 8 = p.align.val.toUInt64.toNat
    simpa [ProgramHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
      List.range', List.foldl, data_get] using read_u64 p.align.val.toUInt64

  all_goals change Format.read ⟨true,false⟩ p.write 56 0 = 0
  all_goals simp [Format.read]

/-- Actual emitted bytes, read by the class-indexed field observer. -/
theorem emitted_program_field (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (i : Nat) (hi : i < e.phdrs.size) (slot : Slot) :
    Format.field ⟨true,false⟩
      ((encodeBody e).extract (e.header.phoff.val+i*phdrSize)
        (e.header.phoff.val+i*phdrSize+phdrSize)) (Format.program ⟨true,false⟩) 0 slot =
      programWord (e.phdrs[i]'hi) slot := by
  have inside : i*phdrSize+phdrSize ≤ e.phdrs.size*phdrSize := by
    change i*56+56 ≤ e.phdrs.size*56; omega
  have same := ByteArray.extract_extract_window (encodeBody e) e.header.phoff.val
    (e.phdrs.size*phdrSize) (i*phdrSize) phdrSize
    (by rw [encodeBody_size_eq]; exact phdr_end_le_encodedFileSize e) inside
  rw [program_bytes e separate] at same
  rw [← same,writeArray_uniform_extract_at_index phdrSize ProgramHeader.write
    ProgramHeader.write_size e.phdrs i hi]
  exact program_field _ slot

#print axioms program_field
#print axioms emitted_program_field
end Patchelf.Elf.AllocationGeometry
