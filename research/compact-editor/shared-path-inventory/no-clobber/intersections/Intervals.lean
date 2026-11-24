import Editor.Header
open Std
open Std.Rco.HasRcoIntersection (intersection)
example {α : Sort _} (f : Nat → Nat → α) (a b c d : Nat) :
    (let ⟨lo,hi⟩ := intersection (a...b) (c...d); f lo hi) = f (max a c) (min b d) := rfl
example (a b c d i : Nat) : i ∈ intersection (a...b) (c...d) ↔ i ∈ (a...b) ∧ i ∈ (c...d) :=
  Rco.LawfulRcoIntersection.mem_intersection_iff

open Editor.Header
-- The proposed new byte has no source byte available for this observer.
example : preserves ByteArray.empty [⟨0,1⟩] [(0,⟨#[0]⟩)] = false := by decide
example : ByteArray.empty.copySlice 0 ⟨#[0]⟩ 0 1 = ⟨#[0]⟩ := by decide
-- Framing enumerates the subscribed intermediate writes, even if the last restores the value.
example : preserves ⟨#[1]⟩ [⟨0,1⟩] [(0,⟨#[2]⟩),(0,⟨#[1]⟩)] = false := by decide
example : emit ⟨#[1]⟩ [(0,⟨#[2]⟩),(0,⟨#[1]⟩)] = ⟨#[1]⟩ := by decide
