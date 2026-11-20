import ClassScalarRead
import ActualEncodedHeader
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.AllocationGeometry
private theorem data_get (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := rfl
theorem header_phoff (h : ElfHeader) :
    Format.field ⟨true,false⟩ h.write (Format.header ⟨true,false⟩) 0 .phoff =
      h.phoff.val.toUInt64.toNat := by
  change Format.read ⟨true,false⟩ h.write 32 8 = h.phoff.val.toUInt64.toNat
  simpa [ElfHeader.write, Format.read, Format.digit, Writer.writeU64, Writer.writeU32,
    Writer.writeU16, List.range', List.foldl,data_get] using read_u64 h.phoff.val.toUInt64
theorem emitted_phoff (e : ElfFile) (separate : e.spliceRegionsDisjoint) :
    Format.field ⟨true,false⟩ (encodeBody e) (Format.header ⟨true,false⟩) 0 .phoff =
      e.header.phoff.val.toUInt64.toNat := by
  change Format.read ⟨true,false⟩ (encodeBody e) 32 8 = _
  rw [header_read e separate _ 32 8 (by decide)]
  exact header_phoff e.header
#print axioms header_phoff
#print axioms emitted_phoff
end Patchelf.Elf.AllocationGeometry
