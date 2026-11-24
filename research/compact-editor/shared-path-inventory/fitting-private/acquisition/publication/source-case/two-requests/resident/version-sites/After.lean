import Sites
import Local
import View
open Editor Header Versions Acquisition
open private grows from Frame
namespace VersionOptic

def indexAfter (src : ByteArray) (ws : Writes) (f : Format) (off : Nat) :=
  numeric f (Fit.projected src ws ⟨off,4⟩ 0 4)

/-- Original structural field agreement elects the same version sites. Each output
    numeric name is calculated from the original four bytes and ordered assignments. -/
theorem after (src : ByteArray) (ws : Writes) (f : Format) (pos size n : Nat) (definition : Bool)
    (room : pos+size ≤ src.size)
    (safe : Fit.Local.permits (sites f src.size pos size n definition).run src ws = true) :
    let out := emit src ws
    (wordQuery f out.size pos size n definition).run.run out =
      ((sites f src.size pos size n definition).run.run src).map (List.map (valueAt (indexAfter src ws f))) := by
  let out := emit src ws
  have growsAll (b : ByteArray) (ls : Writes) : b.size ≤ (emit b ls).size := by
    induction ls generalizing b with
    | nil => exact Nat.le_refl _
    | cons w ws ih => obtain ⟨p,r⟩ := w; exact Nat.le_trans (grows b r p) (ih _)
  have longer : src.size ≤ out.size := growsAll _ _
  have fits := Nat.le_trans room longer
  have param : sites f out.size pos size n definition = sites f src.size pos size n definition := by
    simp only [sites,layout,Nat.not_lt_of_ge room,Nat.not_lt_of_ge fits,ite_false]
  have election := Fit.Local.same _ _ _ safe
  change eval out (wordQuery f out.size pos size n definition) = _
  rw [staged_same,wordsFrom _ _ _ _ _ _ fits,param]
  change ((sites f src.size pos size n definition).run.run out).map _ = _
  rw [election]
  cases e : (sites f src.size pos size n definition).run.run src with
  | error => rfl
  | ok ss =>
    apply congrArg Except.ok
    apply List.map_congr_left
    intro s member
    have srcBound := Nat.le_trans (bounded e s member) room
    have win := Fit.window src ws (⟨s.2.1,4⟩ : Area) 0 4 srcBound
    simp only [Nat.zero_add,Area.bytes,Area.stop,ByteArray.extract_extract,Nat.add_zero,Nat.min_self] at win
    simp only [valueAt,indexAfter]
    rw [←win]; rfl

end VersionOptic
