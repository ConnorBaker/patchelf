import Patchelf.Elf.StoredNeeded
namespace FitRights
theorem stepOk {x : Except String α} {k : α → Except String β} (r : x >>= k = .ok y) :
    ∃ a, x = .ok a ∧ k a = .ok y := by cases x with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,r⟩

/-- In a successful traversal, a retained fact may be acquired at any visited item. -/
theorem loop (xs : List α) (init : β) (body : α → β → Except String (ForInStep β))
    (P : β → Prop) (take : α → Prop)
    (step : ∀ x ∈ xs, ∀ a z, body x a = .ok z → ∃ b, z = .yield b ∧ (P a ∨ take x → P b))
    (entered : P init ∨ ∃ x ∈ xs, take x) (run : forIn xs init body = .ok out) : P out := by
  induction xs generalizing init with
  | nil => cases run; simpa using entered
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨z,hz,rest⟩ := stepOk run
    obtain ⟨b,rfl,keeps⟩ := step x (by simp) init z hz
    apply ih b (fun y h => step y (by simp [h])) _ rest
    rcases entered with old | ⟨y,h,hit⟩
    · exact .inl (keeps (.inl old))
    · rcases List.mem_cons.mp h with rfl | later
      · exact .inl (keeps (.inr hit))
      · exact .inr ⟨y,later,hit⟩

/-- The remaining loops only append/preserve an already established read. -/
theorem keep (xs : List α) (init : β) (body : α → β → Except String (ForInStep β))
    (P : β → Prop) (step : ∀ x ∈ xs, ∀ a z, body x a = .ok z → ∃ b, z = .yield b ∧ (P a → P b))
    (old : P init) (run : forIn xs init body = .ok out) : P out :=
  loop xs init body P (fun _ => False) (fun x h a z hz => by
    obtain ⟨b,eq,ok⟩ := step x h a z hz
    exact ⟨b,eq,by simpa using ok⟩) (.inl old) run
end FitRights
