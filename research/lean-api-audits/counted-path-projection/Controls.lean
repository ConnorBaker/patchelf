import ActualRole
namespace Patchelf.Elf.CountedPath
private local instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a,b with
  | .ok x,.ok y => decidable_of_iff (x=y) (by simp)
  | .error x,.error y => decidable_of_iff (x=y) (by simp)
  | .ok _,.error _ | .error _,.ok _ => .isFalse (by intro h; cases h)
private def request : ByteArray := ⟨#[47,112,0,255]⟩
private def decoy : ByteArray := ⟨#[47,112,0,88,0,47,112,0,255,0]⟩

/-- The selected row finds /p. Full storage exists only at the unused second copy. -/
example : (StringTable.mk decoy).lookup 0 = some (InterpSection.visible request) ∧
    decoy.extract 0 5 ≠ request.push 0 ∧ decoy.extract 5 10 = request.push 0 ∧
    ClassView.requestedCString decoy 0 request = .error "counted string payload differs" :=
  by decide +kernel

/-- A complete visible C-string fits, but the counted suffix is truncated at the pool boundary. -/
example : let truncated : ByteArray := ⟨#[47,112,0,255]⟩
    (StringTable.mk truncated).lookup 0 = some (InterpSection.visible request) ∧
    truncated.extract 0 5 ≠ request.push 0 ∧ (StringTable.mk truncated).lookup 3 = none :=
  by decide +kernel

/-- With no NUL, requestedCString's fast branch trusts the request alone; lookup elects bytes. -/
example : ClassView.requestedCString .empty 0 (⟨#[47,112]⟩ : ByteArray) = .ok ⟨#[47,112]⟩ ∧
    (StringTable.mk .empty).lookup 0 = none := by decide +kernel

end Patchelf.Elf.CountedPath
