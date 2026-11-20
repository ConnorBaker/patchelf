import Patchelf.Elf.ClassView
import Patchelf.Elf.Writer
open Patchelf.Elf
namespace Patchelf.Elf.AllocationGeometry
private theorem bytes_get (a : Array UInt8) (i : Nat) : (⟨a⟩ : ByteArray)[i]? = a[i]? := rfl
private theorem mask (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

theorem read_u64 (v : UInt64) :
    ClassView.Format.read ⟨true,false⟩ (Writer.writeU64 v) 0 8 = v.toNat := by
  simp [ClassView.Format.read, ClassView.Format.digit, Writer.writeU64]
  simp [List.range', List.foldl, bytes_get]
  simp only [mask, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have range := v.toNat_lt_size
  simp only [Nat.reducePow, UInt64.size] at *
  omega

theorem read_u32 (v : UInt32) :
    ClassView.Format.read ⟨true,false⟩ (Writer.writeU32 v) 0 4 = v.toNat := by
  simp [ClassView.Format.read, ClassView.Format.digit, Writer.writeU32]
  simp [List.range', List.foldl, bytes_get]
  simp only [mask, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have range := v.toNat_lt_size
  simp only [Nat.reducePow, UInt32.size] at *
  omega

#print axioms read_u64
#print axioms read_u32
end Patchelf.Elf.AllocationGeometry
