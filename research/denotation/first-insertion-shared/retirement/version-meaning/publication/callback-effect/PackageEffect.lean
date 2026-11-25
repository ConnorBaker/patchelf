import CallbackEffect

open CallbackEffect Finalizers Std.WP
namespace PackageEffect

abbrev Memory := Nat → Nat

def store (atAddr value : Nat) : StateM Memory PUnit :=
  modify fun mem addr => if addr = atAddr then value else mem addr

abbrev oldSlot := 0x220a78
abbrev newSlot := 0x220928
abbrev oldCell := 0x220930
abbrev target := 0x2108b0
abbrev earlierTarget := 0x210820
abbrev completed := 0x230b40

-- The two files read through independently elected words. The common earlier array member
-- is fetched at its original address. This model projects the callback onto retained memory.
private abbrev cells : List (StateM Memory Nat × StateM Memory Nat) :=
  [(getThe Memory <&> (· oldCell), getThe Memory <&> (· oldCell))]
private def dispatch (other : Nat → StateM Memory PUnit) (n : Nat) : StateM Memory PUnit :=
  if n = earlierTarget then store completed 1 else other n
private def agree (p : Memory × Memory) :=
  p.1 oldSlot = p.2 newSlot ∧ p.1 oldCell = earlierTarget ∧ p.2 oldCell = earlierTarget

theorem packageWords (old new : Memory) (other₁ other₂ : Nat → StateM Memory PUnit)
    (sameTarget : old oldSlot = new newSlot) (left : old oldCell = earlierTarget)
    (right : new oldCell = earlierTarget) :
    some (((run (dispatch other₁) (cells.map Prod.fst)).run old).2 oldSlot) =
    some (((run (dispatch other₂) (cells.map Prod.snd)).run new).2 newSlot) := by
  apply lateCall _ _ cells agree (fun m => some (m oldSlot)) (· newSlot) (old,new) ⟨sameTarget,left,right⟩
  · intro p hp
    simp only [cells, List.mem_singleton] at hp
    subst p
    refine ⟨fun (m,n) ⟨eq,hm,hn⟩ => ?_⟩
    change agree (((dispatch other₁ (m oldCell)).run m).2, ((dispatch other₂ (n oldCell)).run n).2)
    dsimp only at hm hn
    rw [hm, hn]
    exact ⟨eq,hm,hn⟩
  · exact fun _ _ h => congrArg some h.1

private def source (a : Nat) : Nat := if a = oldCell then earlierTarget else target
private def clobber (_ : Nat) := store newSlot 0x210860

-- Equal words at entry, followed by one and the same write on each side.
example : source oldSlot = source newSlot := rfl
example : (((run clobber (cells.map Prod.fst)).run source).2 oldSlot,
    ((run clobber (cells.map Prod.snd)).run source).2 newSlot) = (target,0x210860) := rfl

-- Neither word has to stay constant for the eventual dispatches to agree.
example : (((run (fun _ => store oldSlot 0x210860) (cells.map Prod.fst)).run source).2 oldSlot,
    ((run clobber (cells.map Prod.snd)).run source).2 newSlot) = (0x210860,0x210860) := rfl

end PackageEffect
