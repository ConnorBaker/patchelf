import Patchelf.Elf.Adapter
namespace Patchelf.Elf
theorem nameFin (n size : Nat) : n = 0 ∨ n < size ↔ n < max 1 size := by omega
def toFinName {ds : StringSection} (n : SymbolName ds) : Fin (max 1 ds.size) :=
  ⟨n.val, (nameFin _ _).mp n.property⟩
def fromFinName {ds : StringSection} (n : Fin (max 1 ds.size)) : SymbolName ds :=
  ⟨n.val, (nameFin _ _).mpr n.isLt⟩
theorem finRoundTrip {ds : StringSection} (n : SymbolName ds) : fromFinName (toFinName n) = n := rfl
theorem nameRoundTrip {ds : StringSection} (n : Fin (max 1 ds.size)) : toFinName (fromFinName (ds := ds) n) = n := rfl
theorem electedName {ds : StringSection} (n : SymbolName ds) :
    ds.symbolName n = (if (toFinName n).val == 0 then none else ds.toTable.lookup (toFinName n).val) := rfl
end Patchelf.Elf
