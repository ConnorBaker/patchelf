import VersionFields
import Mathlib.Data.Set.Piecewise

open Editor Header

/-- An overwrite restricts a new byte function to the written addresses. -/
def applyWrite (prior : Nat → UInt8) (w : Nat × ByteArray) : Nat → UInt8 :=
  let region : Set Nat := {i | w.1 ≤ i ∧ i < w.1+w.2.size}
  region.piecewise (fun i => w.2[i-w.1]!) prior

theorem interpreted (prior : Nat → UInt8) (ws : Writes) (i : Nat) :
    ws.foldl applyWrite prior i = Fit.paint ws i (prior i) := by
  induction ws generalizing prior with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    rfl
