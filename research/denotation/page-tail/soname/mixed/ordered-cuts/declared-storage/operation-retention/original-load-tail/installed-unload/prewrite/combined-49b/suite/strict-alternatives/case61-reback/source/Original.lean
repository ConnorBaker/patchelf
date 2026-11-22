import Geometry
namespace Reback
private theorem singleton (x y : Nat) (f : Nat → Nat → β) (k : Array (Nat × Nat) → β) :
    fromSource.match_8 (fun _ => β) {toList := [(x,y)]} f k = f x y := rfl
theorem source_bind (src raw : ByteArray) (done : Geometry → Except String α) :
    fromSource src raw done = fromSource src raw pure >>= done := by
  unfold fromSource
  dsimp only
  repeat' first
    | rfl
    | rw [bind_assoc]
    | apply bind_congr; intro x
    | split
    | dsimp only [id_eq]
    | simp only [pure_bind,throw_bind]
  all_goals generalize Array.filter _ _ = xs
  all_goals rcases xs with ⟨_ | ⟨⟨t,i⟩, _ | ⟨h,ts⟩⟩⟩
  all_goals try simp only [singleton]
  all_goals repeat' first
    | rw [singleton]
    | rfl
    | rw [bind_assoc]
    | apply bind_congr; intro x
    | split
    | simp only [pure_bind,throw_bind]
end Reback
