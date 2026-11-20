import Patchelf.Elf.SymbolSection
namespace Patchelf.Elf

theorem zeroMeansNoName (ds : StringSection) :
    ds.symbolName ⟨0, Or.inl rfl⟩ = none := by rfl

theorem positiveNulNamesEmpty (ds : StringSection) (i : Nat)
    (positive : i ≠ 0) (bound : i < ds.size) (nul : ds.bytes[i] = 0) :
    ds.symbolName ⟨i, Or.inr bound⟩ = some ByteArray.empty := by
  have h : i < ds.bytes.size := bound
  simp only [StringSection.symbolName, beq_iff_eq, positive, if_false, StringSection.toTable,
    StringTable.lookup, Nat.not_le.mpr h]
  rw [StringTable.findNullFrom, dif_pos h]
  split <;> rename_i hz
  · exact congrArg some ByteArray.extract_same
  · exact False.elim (hz nul)

theorem namesInEmpty (ds : StringSection) (empty : ds.size = 0) (n : SymbolName ds) :
    n.val = 0 ∧ ds.symbolName n = none := by
  have z := n.property.resolve_right (by omega)
  simp [z, StringSection.symbolName]
end Patchelf.Elf
#print axioms Patchelf.Elf.zeroMeansNoName
#print axioms Patchelf.Elf.positiveNulNamesEmpty
#print axioms Patchelf.Elf.namesInEmpty
