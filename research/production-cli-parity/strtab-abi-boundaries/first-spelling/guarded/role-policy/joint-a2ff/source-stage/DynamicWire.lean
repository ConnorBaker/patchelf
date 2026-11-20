import ClassScalarRead
import FixedPool
open Patchelf.Elf Patchelf.Elf.Writer Patchelf.Elf.ClassView Patchelf.Elf.AllocationGeometry
namespace FirstStage

def pair (r : DynEntry) : Nat × Nat := (r.tag.encodeU64.toNat,r.value.toNat)

theorem field_pair (r : DynEntry) :
    (little.field r.write little.dynamic 0 .tag,little.field r.write little.dynamic 0 .value) = pair r := by
  apply Prod.ext
  · change little.read (writeU64 r.tag.encodeU64 ++ writeU64 r.value) (0+0) 8 = _
    rw [readExtract _ _ 0 8 0 8 (by decide),ByteArray.extract_append_eq_left (a := writeU64 r.tag.encodeU64) (b := writeU64 r.value) (i := 0+8) rfl]
    exact read_u64 _
  · change little.read (writeU64 r.tag.encodeU64 ++ writeU64 r.value) (8+0) 8 = _
    rw [readExtract _ _ 8 8 0 8 (by decide),ByteArray.extract_append_eq_right (a := writeU64 r.tag.encodeU64) (b := writeU64 r.value) (i := 8) (j := 8+8) rfl rfl]
    exact read_u64 _

theorem array_pair (a : Array DynEntry) (i : Nat) (hi : i < a.size) :
    rowWords little (writeArray DynEntry.write a) i = pair a[i] := by
  have read (slot : Slot) :
      little.field (writeArray DynEntry.write a) little.dynamic (i*little.dynamic.size) slot =
      little.field a[i].write little.dynamic 0 slot := by
    rw [←Nat.add_zero (i*little.dynamic.size),fieldExtract _ _ _ _ 16 0 _ (by decide)]
    exact congrArg (fun b => little.field b little.dynamic 0 slot)
      (writeArray_uniform_extract_at_index 16 DynEntry.write DynEntry.write_size a i hi)
  dsimp only [rowWords]
  rw [read,read,field_pair]

end FirstStage
#print axioms FirstStage.array_pair
