import Editor.StringPool

namespace LockedIndex
open Editor.StringPool

/-- The old initializer word supplies the index. Allocate only through the requested NUL. -/
def realize (base name : ByteArray) (index : Nat) : ByteArray :=
  base ++ ByteArray.mk (Array.replicate (index - base.size) 0) ++ name.push 0

theorem realizes (base name : ByteArray) (index : Nat) (afterBase : base.size ≤ index)
    (clean : 0 ∉ name.data) :
    let out := realize base name index
    out.size = index + name.size + 1 ∧ lookup out index = .ok name ∧
      ∀ j old, lookup base j = .ok old → lookup out j = .ok old := by
  let gap := ByteArray.mk (Array.replicate (index-base.size) 0)
  have length : (base ++ gap).size = index := by
    rw [ByteArray.size_append, show gap.size = index-base.size from Array.size_replicate]
    omega
  exact ⟨by change ((base ++ gap) ++ name.push 0).size = _
            rw [ByteArray.size_append,length,ByteArray.size_push]; omega,
         by have read := allocated (base ++ gap) name clean
            rw [length] at read
            exact read,
         fun _ _ h => retained _ _ (retained _ gap h)⟩

/-- Every spelling at this exact numeric index occupies at least the chosen extent. -/
theorem lowerBound {pool name : ByteArray} {i : Nat} (read : lookup pool i = .ok name) :
    i + name.size + 1 ≤ pool.size := by
  unfold lookup at read
  split at read
  · rename_i k hit
    cases read
    have bounds : i ≤ k ∧ k < pool.size := by
      change ByteArray.findIdx?.loop pool (· == 0) i = some k at hit
      fun_induction ByteArray.findIdx?.loop generalizing k with
      | case1 j h p => cases hit; exact ⟨Nat.le_refl _,h⟩
      | case2 j h p ih => exact ⟨by have := (ih k hit).1; omega,(ih k hit).2⟩
      | case3 _ _ => contradiction
    rw [ByteArray.size_extract]; omega
  · contradiction

theorem budget {base name : ByteArray} {i capacity : Nat} (afterBase : base.size ≤ i) (clean : 0 ∉ name.data) :
    (∃ out, out.size ≤ capacity ∧ lookup out i = .ok name ∧
      ∀ j old, lookup base j = .ok old → lookup out j = .ok old) ↔ i + name.size + 1 ≤ capacity := by
  constructor
  · rintro ⟨_,fits,read,_⟩; exact Nat.le_trans (lowerBound read) fits
  · intro fits
    obtain ⟨size,read,kept⟩ := realizes base name i afterBase clean
    exact ⟨_,size ▸ fits,read,kept⟩

end LockedIndex
