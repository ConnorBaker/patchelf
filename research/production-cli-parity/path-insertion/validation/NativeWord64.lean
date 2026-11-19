import NativeWord
namespace Patchelf.Research.TypedTables
open Elf ClassView

theorem read64 (bs : ByteArray) (off : Nat) :
    (Format.mk true false).read bs off 8 = (Reader.readU64 bs off).toNat := by
  have halves : (Format.mk true false).read bs off 8 =
      (Format.mk true false).read bs (off+4) 4 * 2^32 +
      (Format.mk true false).read bs off 4 := by
    simp [Format.read,Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size,List.range'_succ,
      Nat.add_assoc]
    omega
  rw [halves,read32,read32]
  simp only [Reader.readU64,UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt32.toNat_toUInt64]
  have lo := UInt32.toNat_lt (Reader.readU32 bs off)
  have hi := UInt32.toNat_lt (Reader.readU32 bs (off+4))
  change _ = (Reader.readU32 bs off).toNat ||| ((Reader.readU32 bs (off+4)).toNat <<< 32) % 2^64
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.or_comm,
    Nat.mul_comm (Reader.readU32 bs (off+4)).toNat,←Nat.two_pow_add_eq_or_of_lt lo]
end Patchelf.Research.TypedTables
