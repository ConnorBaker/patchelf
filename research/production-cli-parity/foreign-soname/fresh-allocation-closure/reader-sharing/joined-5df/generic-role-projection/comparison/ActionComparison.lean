import BaselineAction

namespace Patchelf.Research.ActionComparison
open Elf ClassView StoredNeeded

def forget {v src ws action} (r : Soname.ActionReadback v src ws action) :
    BaselineAction.ActionReadback v src ws action :=
  ⟨r.before,r.source,r.targetView,r.target,r.direct⟩

private theorem sameBind (e : Except String α) (next : α → Except String β)
    (old : α → Except String γ) (forget : β → γ)
    (eq : ∀ x, (next x).map forget = old x) :
    (e >>= next).map forget = (e >>= old) := by
  cases e with
  | error _ => rfl
  | ok x => exact eq x

private theorem sameEq (e : Except String α) (f g : α → Except String β)
    (eq : ∀ a, f a = g a) : (e >>= f) = (e >>= g) := by rw [funext eq]

theorem direct_eq {v src ws frames count} :
    Soname.qualifyDirect v src ws frames count = BaselineAction.qualifyDirect v src ws frames count := by
  simp only [Soname.qualifyDirect,Soname.qualifyDirectRole,BaselineAction.qualifyDirect,bind_assoc,pure_bind]
  iterate 10 (apply sameEq; intro)
  split
  rename_i eq
  cases congrArg Subtype.val eq
  rfl

theorem projection_eq {v src ws action count} (original : view src = .ok v) :
    (Soname.qualifyProjection v src ws action count original).map (forget ∘ Soname.RoleProjection.toActionReadback) =
      BaselineAction.qualifyAction v src ws action count original := by
  unfold Soname.qualifyProjection BaselineAction.qualifyAction
  simp only [← direct_eq,Soname.qualifyDirect,bind_assoc]
  repeat' first | apply sameBind; rintro ⟨_,_,_⟩ | apply sameBind; rintro ⟨_,_⟩ | apply sameBind; intro
  simp only [bind_assoc,pure_bind]
  repeat' apply sameBind; intro
  rfl

theorem action_eq {v src ws action count} (original : view src = .ok v) :
    (Soname.qualifyAction v src ws action count original).map forget =
      BaselineAction.qualifyAction v src ws action count original := by
  rw [← projection_eq original]
  unfold Soname.qualifyAction
  cases Soname.qualifyProjection v src ws action count original <;> rfl

theorem roles_eq {v src ws text} (original : view src = .ok v) :
    (Soname.qualifyRoles v src ws text original).map forget =
      BaselineAction.qualifyRoles v src ws text original :=
  action_eq original

theorem roles_before {v src ws text} (original : view src = .ok v) :
    (do return (← BaselineAction.qualifyRoles v src ws text original).before) =
    (do return (← Soname.qualifyProjection v src ws (sonameRequest · text) id original).before) := by
  unfold BaselineAction.qualifyRoles
  rw [← projection_eq original]
  cases Soname.qualifyProjection v src ws (sonameRequest · text) id original <;> rfl

#print axioms direct_eq
#print axioms projection_eq
#print axioms action_eq
#print axioms roles_eq
end Patchelf.Research.ActionComparison
