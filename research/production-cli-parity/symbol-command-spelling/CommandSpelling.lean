import Patchelf.Elf.SymbolSection
namespace Patchelf.Elf

/-- A command comparing spelling through a genuine leading NUL projects NoName
    to the empty C string, while positive offsets use the ABI name reader. -/
theorem commandSpelling (ds : StringSection) (n : SymbolName ds)
    (h : 0 < ds.bytes.size) (z : ds.bytes[0] = 0) :
    ds.toTable.lookup n.val =
      if n.val = 0 then some ByteArray.empty else ds.symbolName n := by
  by_cases hn : n.val = 0
  · simp only [hn, if_true, StringSection.toTable, StringTable.lookup, Nat.not_le.mpr h]
    rw [StringTable.findNullFrom, dif_pos h]
    simp [z, ByteArray.extract_same]
  · simp [hn, StringSection.symbolName]

/-- With no backing bytes even offset zero fails the raw command lookup. -/
theorem unbackedCommandSpelling (ds : StringSection) (n : SymbolName ds)
    (empty : ds.bytes.size = 0) : ds.toTable.lookup n.val = none := by
  simp [StringSection.toTable,StringTable.lookup,empty]
end Patchelf.Elf
