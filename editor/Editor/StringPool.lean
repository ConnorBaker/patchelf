import Init.Data.ByteArray.Lemmas
import Init.Data.Array.Find

namespace Editor.StringPool

/-- Read from an arbitrary offset through the first NUL, including suffix and empty names. -/
def lookup (pool : ByteArray) (i : Nat) : Except String ByteArray :=
  let suffix := pool.data.extract i pool.size
  match suffix.findIdx? (· == 0) with
  | some k => .ok ⟨suffix.extract 0 k⟩
  | none => .error "invalid string-table reference"

private theorem extractTail (a b : Array α) (i : Nat) (bound : i ≤ a.size) :
    (a ++ b).extract i (a ++ b).size = a.extract i a.size ++ b := by
  rw [Array.extract_append]
  simp only [Array.size_append,Nat.sub_eq_zero_of_le bound,Nat.add_sub_cancel_left,
    Array.extract_size]
  congr 1
  rw [Array.extract_eq_extract_right]; omega

theorem retained (pool tail : ByteArray) {i name} (old : lookup pool i = .ok name) :
    lookup (pool ++ tail) i = .ok name := by
  dsimp only [lookup] at *
  cases hk : (pool.data.extract i pool.size).findIdx? (· == 0) with
  | none => rw [hk] at old; contradiction
  | some k =>
    rw [hk] at old
    have lt := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hi : i ≤ pool.data.size := by simp only [Array.size_extract,ByteArray.size] at lt; omega
    rw [ByteArray.data_append,show (pool ++ tail).size = (pool.data ++ tail.data).size by simp,
      extractTail _ _ _ hi, Array.findIdx?_append]
    rw [show pool.data.size = pool.size by rfl, hk]
    simp only [Option.some_or]
    rw [Array.extract_append]
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_sub,Array.extract_zero,Array.append_empty]
    exact old

theorem allocated (pool name : ByteArray) (clean : 0 ∉ name.data) :
    lookup (pool ++ name.push 0) pool.size = .ok name := by
  have absent : name.data.findIdx? (· == 0) = none := Array.findIdx?_eq_none_iff.mpr (by
    intro x hx; simpa using fun e : x = 0 => clean (e ▸ hx))
  dsimp only [lookup]
  rw [ByteArray.data_append,show (pool ++ name.push 0).size = (pool.data ++ (name.push 0).data).size by simp,
    extractTail _ _ pool.size (Nat.le_refl _)]
  simp only [ByteArray.size, Array.extract_size_left, Array.empty_append, ByteArray.push,
    Array.findIdx?_push, absent, beq_self_eq_true, if_true, Option.none_or]
  congr 2
  rw [Array.extract_push_of_le (Nat.le_refl _), Array.extract_size]

/-- A chosen index reads the requested string; all previously assigned indices remain valid. -/
structure Choice (base name : ByteArray) where
  bytes : ByteArray
  index : Nat
  grows : ∃ tail, bytes = base ++ tail
  reads : lookup bytes index = .ok name

private def stored (pool name : ByteArray) : Option { i // lookup pool i = .ok name } := Id.run do
  let first := name[0]?.getD 0
  for i in [:pool.size-name.size] do
    if pool[i]? == some first && pool[i+name.size]? == some 0 &&
        pool.extract i (i+name.size) == name then
      match h : lookup pool i with
      | .ok actual => if eq : actual = name then return some ⟨i,h.trans (congrArg Except.ok eq)⟩
      | .error _ => pure ()
  return none

def intern (pool name : ByteArray) (clean : 0 ∉ name.data) : Choice pool name :=
  match stored pool name with
  | some ⟨i,h⟩ => ⟨pool,i,.intro .empty ByteArray.append_empty.symm,h⟩
  | none => ⟨pool ++ name.push 0,pool.size,.intro _ rfl,allocated pool name clean⟩

end Editor.StringPool
