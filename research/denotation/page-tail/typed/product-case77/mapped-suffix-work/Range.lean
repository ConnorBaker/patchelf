import Patchelf.Elf.ClassObjects
namespace Tail
private theorem startSkip (a b : List Nat) (f : Nat → β → Except String (ForInStep β))
    (h : ∀ i ∈ a, ∀ s, f i s = .ok (.yield s)) (s : β) :
    forIn (a++b) s f = forIn b s f := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append,List.forIn_cons,h i (by simp) s, bind, Except.bind]
    exact ih (fun j hj => h j (by simp [hj]))
private theorem endSkip (a b : List Nat) (f : Nat → β → Except String (ForInStep β))
    (h : ∀ i ∈ b, ∀ s, f i s = .ok (.yield s)) (s : β) :
    forIn (a++b) s f = forIn a s f := by
  induction a generalizing s with
  | nil => exact startSkip b [] f h s |> (by simpa using ·)
  | cons i a ih =>
    simp only [List.cons_append,List.forIn_cons]
    cases q : f i s with
    | error _ => rfl
    | ok step => cases step <;> simp [bind,Except.bind,ih]

theorem forIn_clip (lo hi n : Nat) (order : lo ≤ hi) (bound : hi ≤ n)
    (f : Nat → β → Except String (ForInStep β)) (s : β)
    (skip : ∀ i, i < n → i < lo ∨ hi ≤ i → ∀ s, f i s = .ok (.yield s)) :
    forIn [:n] s f = forIn [lo:hi] s f := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  simp
  have split : List.range' 0 n =
      List.range' 0 lo ++ (List.range' lo (hi-lo) ++ List.range' hi (n-hi)) := by
    have rest := List.range'_append_1 (s:=lo) (m:=hi-lo) (n:=n-hi)
    have all := List.range'_append_1 (s:=0) (m:=lo) (n:=n-lo)
    rw [show lo+(hi-lo)=hi by omega,show hi-lo+(n-hi)=n-lo by omega] at rest
    simpa [rest,show lo+(n-lo)=n by omega] using all.symm
  rw [split,startSkip,endSkip]
  · intro i h; obtain ⟨x,y⟩ := List.mem_range'_1.mp h; exact skip i (by omega) (.inr x)
  · intro i h; have hlt := (List.mem_range'_1.mp h).2; exact skip i (by omega) (.inl (by omega))
end Tail
