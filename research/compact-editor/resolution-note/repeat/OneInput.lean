import Main
import Init.Data.Range.Lemmas
import Batteries.Tactic.OpenPrivate
open Editor
open private Command Command.mk Command.inputs Command.output options change readInput from Main

def CommandLaw.fileCommand (file : Option String) (build : Bool) (page : Option Nat) (noDefault : Bool := false) : Command :=
  Command.mk file.toArray none none page false .empty false none false none false none false false {} noDefault false build
    [] [] {} false false false none none []

abbrev CommandLaw.start := CommandLaw.fileCommand none false none

theorem CommandLaw.typeWord (head : Header.check src = .ok ()) :
    ∃ et, Header.word src 16 2 (src[5]! == 2) = .ok et := by
  have hs : 18 ≤ src.size := by
    by_cases tooShort : 18 ≤ src.size
    · exact tooShort
    have lt : src.size < (if src.data[4]? == some 1 then 52 else 64) := by split <;> omega
    unfold Header.check at head
    split at head <;> simp_all
  unfold Header.word
  simp only [show ¬16+2 > src.size from by omega, if_false]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ⟨_,rfl⟩

theorem CommandLaw.bindIO {α β : Type} (x : IO α) (f : α → IO β) (w) :
    (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := by
  change EST.bind x f w = _; unfold EST.bind; cases x w <;> rfl
theorem CommandLaw.catchIO {α : Type} (x : IO α) (f : IO.Error → IO α) (w) :
    (tryCatch x f) w = (match x w with | .ok a s => .ok a s | .error e s => f e s) := by
  change EST.tryCatch x f w = _; unfold EST.tryCatch; cases x w <;> rfl
theorem CommandLaw.pureIO {α : Type} (a : α) (w) : (pure a : IO α) w = .ok a w := rfl
