import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace PreparedPolicy
variable {α β κ ε : Type u}
def priority (earlier : Option (Except ε α)) (later : Unit → Option (Except ε α)) :=
  if earlier.any Except.isOk then earlier else
    Option.merge (fun p q => MonadExcept.orelse' p q) earlier (later ())

theorem allPayloads (earlier later : Option (Except ε α)) :
    priority earlier (fun _ => later) = match earlier, later with
      | some (.ok w), _ | _, some (.ok w) => some (.ok w)
      | some (.error e), _ | _, some (.error e) => some (.error e)
      | none, none => none := by
  rcases earlier with _ | (_ | _) <;> rcases later with _ | (_ | _) <;> rfl

def firstPrepared (make : Bool → Except κ β) (prepare : β → Except ε α) :=
  let attempt := fun adaptive => (make adaptive).toOption.map prepare
  priority (attempt false) (fun _ => attempt true)

attribute [local irreducible] moveOrdinaryPool preparePathOrNeeded
theorem actual : firstPrepared (fun adaptive => moveOrdinaryPool input e raw adaptive)
    (fun b => preparePathOrNeeded a opts path input b) = movedPublication? a opts path input e raw := by
  unfold firstPrepared priority movedPublication?
  cases h₁ : moveOrdinaryPool input e raw false with
  | error _ =>
    cases h₂ : moveOrdinaryPool input e raw true with
    | error _ => simp [ForIn.forIn,h₁,h₂,Id.run,pure,bind,Except.toOption]
    | ok y => cases h₃ : preparePathOrNeeded a opts path input y <;>
        simp [ForIn.forIn,h₁,h₂,h₃,Id.run,pure,bind,Except.toOption] <;> rfl
  | ok x =>
    cases h₃ : preparePathOrNeeded a opts path input x with
    | ok _ => simp [ForIn.forIn,h₁,h₃,Id.run,pure,bind,Except.toOption,Except.isOk,Except.toBool] <;> rfl
    | error _ =>
      cases h₂ : moveOrdinaryPool input e raw true with
      | error _ => simp [ForIn.forIn,h₁,h₂,h₃,Id.run,pure,bind,Except.toOption] <;> rfl
      | ok y => cases h₄ : preparePathOrNeeded a opts path input y <;>
          simp [ForIn.forIn,h₁,h₂,h₃,h₄,Id.run,pure,bind,Except.toOption,Except.isOk,Except.toBool] <;> rfl

end PreparedPolicy
