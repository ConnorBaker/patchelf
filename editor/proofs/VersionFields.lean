import Window

/-! Compute each numeric field from source bytes and ordered writes. Version record links elect the four-byte fields. -/

open Editor Header Versions Acquisition FileReading
open private grows from Editor.Frame

namespace Fit

theorem emit_grows (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.le_trans (grows src w.2 w.1) (ih _)

end Fit

namespace VersionFields

def filled (src : ByteArray) (ws : Writes) (f : Format) (ss : List (Named Unit)) : Except String (List (Named Nat)) :=
  ss.mapM fun s => do return (s.1,s.2.1,←f.read (Fit.projected src ws ⟨s.2.1,4⟩) 0 4)

/-- The source section's real structural query supplies the offsets. Each value can
    change independently, even when the ordered assignments extend the file. -/
theorem fromSites (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (d : Bool)
    (ss : List (Named Unit)) (elected : (sites f src.size p size n d).run.run src = .ok ss)
    (room : p + size ≤ src.size) (safe : Fit.Local.permits (sites f src.size p size n d).run src ws = true)
    (fits : ∀ s ∈ ss, s.2.1+4 ≤ src.size) :
    eval (emit src ws) (wordQuery f (emit src ws).size p size n d) = filled src ws f ss := by
  let out := emit src ws
  have longer : p+size ≤ out.size := Nat.le_trans room (Fit.emit_grows src ws)
  have param : sites f out.size p size n d = sites f src.size p size n d := by
    simp only [sites,layout,Nat.not_lt_of_ge room,Nat.not_lt_of_ge longer,ite_false]
  have election := (Fit.Local.same _ _ _ safe).trans elected
  change eval out (wordQuery ..) = _
  unfold wordQuery; rw [evalBind,param]
  change ((sites f src.size p size n d).run.run out >>= _) = _
  rw [election,okBind]
  let g (s : Named Unit) : Reading (Named Nat) := do return (s.1,s.2.1,←field f s.2.1 4)
  let h (s : Named Unit) : Except String (Named Nat) := do return (s.1,s.2.1,←f.read (Fit.projected src ws ⟨s.2.1,4⟩) 0 4)
  have each (s : Named Unit) (bound : s.2.1+4 ≤ src.size) : eval out (g s) = h s := by
    have win := Fit.window src ws (⟨s.2.1,4⟩ : Area) bound
    have scalar : eval out (field f s.2.1 4) = f.read (Fit.projected src ws ⟨s.2.1,4⟩) 0 4 := by
      rw [←win]; unfold field; rw [evalBind]
      change eval out (liftExcept (f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4)) = f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4
      cases f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4 <;> rfl
    simp only [g,h,evalBind,scalar,evalPure]; rfl
  have loop (xs : List (Named Unit)) (acc : List (Named Nat)) (bounded : ∀ x ∈ xs, x.2.1+4 ≤ src.size) :
      eval out (List.mapM.loop g xs acc) = List.mapM.loop h xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mapM.loop,evalBind,each _ (bounded x List.mem_cons_self)]
      cases h x with
      | error => rfl
      | ok y => exact ih _ (fun s hs => bounded s (List.mem_cons_of_mem _ hs))
  exact loop ss [] fits

end VersionFields
