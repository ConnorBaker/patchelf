import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2
namespace CacheRemoval
theorem selectOk (f : α → Except ε β) (p : α → Bool) (q : β → Bool)
    {xs : List α} {ys : List β} (seen : xs.mapM f = .ok ys)
    (per : ∀ x y, y ∈ ys → f x = .ok y → p x = q y) :
    (xs.filter p).mapM f = .ok (ys.filter q) := by
  have related := List.mapM_eq_ok_iff_forall₂.mp seen
  have withMember : List.Forall₂ (fun x y => f x = .ok y ∧ y ∈ ys) xs ys :=
    List.forall₂_of_length_eq_of_get related.length_eq fun _ hx hy => ⟨related.get hx hy, List.get_mem ..⟩
  apply List.mapM_eq_ok_iff_forall₂.mpr
  exact (List.rel_filter (fun {_ _} h => iff_of_eq (congrArg (· = true) (per _ _ h.2 h.1))) withMember).imp
    (fun _ _ h => h.1)
