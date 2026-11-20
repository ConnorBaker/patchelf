import ClassScalarRead
import NameLinks
import Patchelf.Elf.ByteLevel
open Patchelf.Elf Patchelf.Elf.Writer Patchelf.Elf.ClassView Patchelf.Elf.AllocationGeometry
namespace FixedOrigin.GrowingNames.Wire

abbrev little : Format := ⟨true,false⟩
def rowWords (f : Format) (payload : ByteArray) (i : Nat) :=
  (f.field payload f.dynamic (i*f.dynamic.size) .tag, f.field payload f.dynamic (i*f.dynamic.size) .value)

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


/-- Reopens the actual encoded prefix up to the first physical DT_NULL, ignoring all later rows. -/
theorem numeric (raw : Array DynEntry) (n : Nat) (bound : n < raw.size)
    (active : ∀ i : Fin n, (pair (raw[i.val]'(by have := i.isLt; omega))).1 ≠ 0)
    (stop : (pair raw[n]).1 = 0) (b : ByteArray) (s : Span)
    (inside : s.within b.size) (width : s.len = raw.size * 16)
    (bytes : s.bytes b = writeArray DynEntry.write raw) :
    little.rows b s = .ok (Array.ofFn fun i : Fin n => pair (raw[i.val]'(by have := i.isLt; omega))) := by
  let rs := Array.ofFn fun i : Fin n => pair (raw[i.val]'(by have := i.isLt; omega))
  have sz : rs.size = n := by simp [rs]
  have fields (i : Nat) (h : i < raw.size) :
      (little.field b little.dynamic (s.pos+i*16) .tag,little.field b little.dynamic (s.pos+i*16) .value) = pair raw[i] := by
    have atField (k : Slot) := fieldExtract little b little.dynamic s.pos s.len (i*16) k
      (show i*16+16 ≤ s.len by omega)
    rw [atField .tag,atField .value]
    change rowWords little (s.bytes b) i = _
    rw [bytes]
    exact array_pair raw i h
  apply DynamicRows.decode_rows little b s rs inside
  · change s.len % 16 = 0; simp [width]
  · change rs.size < s.len / 16; simpa [width,sz] using bound
  · intro i
    have hi : i.val < n := by simpa [sz] using i.isLt
    have eq := fields i.val (by omega)
    change _ ≠ 0 ∧ _ = _ ∧ _ = _
    exact ⟨by simpa [rs] using active ⟨i.val,hi⟩, by simpa [rs] using congrArg Prod.fst eq,
      by simpa [rs] using congrArg Prod.snd eq⟩
  · change little.field b little.dynamic (s.pos+rs.size*16) .tag = 0
    rw [sz]
    exact (congrArg Prod.fst (fields n bound)).trans stop

end FixedOrigin.GrowingNames.Wire
#print axioms FixedOrigin.GrowingNames.Wire.numeric
