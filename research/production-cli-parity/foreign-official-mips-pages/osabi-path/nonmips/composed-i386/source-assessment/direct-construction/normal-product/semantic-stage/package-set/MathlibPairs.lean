import Mathlib.Data.List.Forall2
theorem forall2_from_paired {old fresh : List α} {r : α → α → Prop}
    (len : old.length=fresh.length) (each : ∀ p ∈ old.zip fresh, r p.1 p.2) :
    List.Forall₂ r old fresh :=
  List.forall₂_iff_zip.mpr ⟨len,fun hab => each _ hab⟩

example : ¬ List.Forall₂ (· = ·) [4,4] [4] := by
  intro h
  have := List.forall₂_iff_zip.mp h |>.1
  contradiction
