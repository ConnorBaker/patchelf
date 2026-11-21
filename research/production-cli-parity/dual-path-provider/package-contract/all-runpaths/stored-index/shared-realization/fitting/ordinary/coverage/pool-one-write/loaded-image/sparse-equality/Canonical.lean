import Std.Data.ExtHashMap
namespace ObjectSparse
abbrev Payload := Nat × Std.ExtHashMap Nat UInt8
def Normal (p : Payload) : Prop := ∀ i v, p.2[i]? = some v → i < p.1 ∧ v ≠ 0
def value (p : Payload) (i : Nat) : UInt8 := p.2[i]?.getD 0

theorem eq_iff (p q : Payload) (hp : Normal p) (hq : Normal q) :
    (p == q) = true ↔ p.1 = q.1 ∧ ∀ i < p.1, value p i = value q i := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · intro ⟨size,read⟩
    apply Prod.ext size
    apply Std.ExtHashMap.ext_getElem?
    intro i
    cases a : p.2[i]? <;> cases b : q.2[i]? <;> simp_all [Normal,value] <;> grind

theorem empty_normal (n : Nat) : Normal (n,∅) := by simp [Normal]

theorem insert_normal {n : Nat} {m : Std.ExtHashMap Nat UInt8} (old : Normal (n,m))
    (inside : i < n) (nonzero : v ≠ 0) : Normal (n,m.insert i v) := by
  intro k x atKey
  rw [Std.ExtHashMap.getElem?_insert] at atKey
  split at atKey <;> simp_all [Normal] <;> grind

def fromDense (b : ByteArray) : Payload := Id.run do
  let mut m : Std.ExtHashMap Nat UInt8 := ∅
  for i in [:b.size] do
    let v := b[i]!
    if v != 0 then m := m.insert i v
  return (b.size,m)

#guard (((8,∅) : Payload) == (8,(∅ : Std.ExtHashMap Nat UInt8).insert 4 0)) = false
#guard (((8,∅) : Payload) == (8,(∅ : Std.ExtHashMap Nat UInt8).insert 8 9)) = false
#guard (((8,(∅ : Std.ExtHashMap Nat UInt8).insert 0 7 |>.insert 1 8) : Payload) ==
  (8,(∅ : Std.ExtHashMap Nat UInt8).insert 1 8 |>.insert 0 7)) = true
end ObjectSparse
