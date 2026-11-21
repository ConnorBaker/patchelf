import Patchelf.CLI.Maps
namespace Patchelf.CLI
/-- Both coordinates are in the same 64-bit virtual DYNAMIC, before and after compaction. -/
theorem compact_referent (base value : UInt64) (i keep : Nat) (h : keep ≤ i) :
    base + (keep*16).toUInt64 + (value + ((i-keep)*16).toUInt64) =
    base + (i*16).toUInt64 + value := by
  have pos : i*16 = keep*16+(i-keep)*16 := by omega
  conv => rhs; rw [pos]
  simp only [Nat.toUInt64, UInt64.ofNat_add]
  ac_rfl
end Patchelf.CLI
