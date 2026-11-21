import Patchelf.Elf.Reader
import Patchelf.Elf.ClassView
namespace Patchelf.Research.TypedTables
open Elf ClassView

private theorem getByte (b : ByteArray) (i : Nat) :
    b[i]?.getD 0 = Reader.readU8 b i := by
  by_cases h : i < b.size <;> simp [Reader.readU8,h]

private theorem combine32 (a b c d : UInt8) :
    ((d.toNat * 256 + c.toNat) * 256 + b.toNat) * 256 + a.toNat =
      (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat := by
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32]
  have av : a.toNat < 256 := a.toNat_lt
  have bv : b.toNat < 256 := b.toNat_lt
  have cv : c.toNat < 256 := c.toNat_lt
  have dv : d.toNat < 256 := d.toNat_lt
  change _ = (a.toNat ||| (b.toNat <<< 8) % 2^32 ||| (c.toNat <<< 16) % 2^32 ||| (d.toNat <<< 24) % 2^32)
  simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show b.toNat*2^8 < 2^32 by omega),
    Nat.mod_eq_of_lt (show c.toNat*2^16 < 2^32 by omega), Nat.mod_eq_of_lt (show d.toNat*2^24 < 2^32 by omega)]
  have merge (k lo hi : Nat) (small : lo < 2^k) : lo ||| hi * 2^k = hi * 2^k + lo := by
    rw [Nat.or_comm, Nat.mul_comm hi, ← Nat.two_pow_add_eq_or_of_lt small]
  rw [merge 8 _ _ av,merge 16 _ _ (by omega),merge 24 _ _ (by omega)]
  omega

theorem read32 (bs : ByteArray) (off : Nat) :
    (Format.mk true false).read bs off 4 = (Reader.readU32 bs off).toNat := by
  simp only [Format.read, Std.Legacy.Range.forIn_eq_forIn_range']
  change (((0*256 + (bs[off+3]?.getD 0).toNat)*256 + (bs[off+2]?.getD 0).toNat)*256 +
    (bs[off+1]?.getD 0).toNat)*256 + (bs[off+0]?.getD 0).toNat = _
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,getByte]
  exact combine32 _ _ _ _
end Patchelf.Research.TypedTables
