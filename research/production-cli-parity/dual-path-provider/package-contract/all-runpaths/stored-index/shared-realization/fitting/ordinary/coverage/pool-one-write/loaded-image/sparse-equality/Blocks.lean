import Std.Data.ExtHashMap
import Patchelf.Elf.ClassPlacement
namespace ObjectBlocks
local instance : LawfulBEq ByteArray := Patchelf.Elf.ClassView.byteArrayLawfulBEq
abbrev Payload := Nat × Std.ExtHashMap Nat ByteArray
def width (n k : Nat) := min 4096 (n-k*4096)
def zeros (len : Nat) : ByteArray := ⟨Array.replicate len 0⟩
def block (p : Payload) (k : Nat) : ByteArray := p.2[k]?.getD (zeros (width p.1 k))
def value (p : Payload) (i : Nat) : Option UInt8 := (block p (i/4096))[i%4096]?
def Normal (p : Payload) : Prop := ∀ k b, p.2[k]? = some b →
  b.size = width p.1 k ∧ b ≠ zeros (width p.1 k)

theorem block_size {p : Payload} (h : Normal p) (k : Nat) : (block p k).size = width p.1 k := by
  unfold block
  cases e : p.2[k]? with
  | none => exact Array.size_replicate
  | some b => exact (h k b e).1

theorem eq_iff (p q : Payload) (hp : Normal p) (hq : Normal q) :
    (p == q) = true ↔ p.1 = q.1 ∧ ∀ i < p.1, value p i = value q i := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl; exact ⟨rfl,fun _ _ => rfl⟩
  · intro ⟨size,read⟩
    apply Prod.ext size
    apply Std.ExtHashMap.ext_getElem?
    intro k
    have blocks : block p k = block q k := by
      apply ByteArray.ext_getElem ((block_size hp k).trans (size ▸ block_size hq k).symm)
      intro j hj hj'
      have lt := hj
      rw [block_size hp] at lt
      have inBlock : j < 4096 := Nat.lt_of_lt_of_le lt (Nat.min_le_left ..)
      have inObject : k*4096+j < p.1 := by dsimp [width] at lt; omega
      have seen := read _ inObject
      simpa only [value,show (k*4096+j)/4096 = k by omega,show (k*4096+j)%4096 = j by omega,
        getElem?_pos (block p k) j hj,getElem?_pos (block q k) j hj',Option.some.injEq] using seen
    unfold block at blocks
    cases a : p.2[k]? <;> cases b : q.2[k]? <;> simp_all [Normal] <;> grind
theorem empty_normal (n : Nat) : Normal (n,∅) := by simp [Normal]

theorem insert_normal {n : Nat} {m : Std.ExtHashMap Nat ByteArray} {b : ByteArray}
    (old : Normal (n,m)) (fits : b.size = width n k) (nz : b.data.any (· != 0) = true) :
    Normal (n,m.insert k b) := by
  have different : b ≠ zeros (width n k) := by
    rintro rfl
    obtain ⟨x,mem,yes⟩ := Array.any_eq_true.mp nz
    simp [zeros] at yes
  intro i v atKey
  rw [Std.ExtHashMap.getElem?_insert] at atKey
  split at atKey <;> simp_all [Normal] <;> grind
end ObjectBlocks
