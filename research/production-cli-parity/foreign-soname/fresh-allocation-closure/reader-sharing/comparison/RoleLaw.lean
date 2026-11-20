import OldRoles
namespace Patchelf.Research.Soname
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

theorem directValue {v src ws} (h : Licensed src ws (MappedElection.support src v)) :
    (do return (← Old.qualifyDirect v src ws h).val) = (do
      let q ← qualifyDirect v src ws h
      return (← marked (refStrings (q.val.pool.bytes src) q.val.rows)).val) := by
  simp only [qualifyDirect,Old.qualifyDirect,bind_assoc,pure_bind]

private theorem afterRead (x : Except String α) {k l : α → Except String β}
    (same : ∀ a, k a = l a) : (x >>= k) = (x >>= l) := congrArg (x >>= ·) (funext same)

theorem sameRoles {v src ws text} (vr : view src = .ok v) :
    (do return (← Old.qualifyRoles v src ws text vr).before) =
    (do return (← qualifyRoles v src ws text vr).before) := by
  simp only [Old.qualifyRoles,qualifyRoles,bind_assoc,pure_bind]
  repeat' (apply afterRead; intro x; cases x)
  rename_i frame before hs linked hl
  have h := directValue frame
  cases old : Old.qualifyDirect v src ws frame <;> cases new : qualifyDirect v src ws frame
  all_goals simp only [old,new,bind,Except.bind,pure,Except.pure] at h ⊢
  all_goals try contradiction
  all_goals try (cases h; rfl)
  all_goals rename_i q
  all_goals obtain ⟨role,hr,hp⟩ := q
  all_goals cases record : marked (refStrings (role.pool.bytes src) role.rows) <;> simp [record] at h ⊢
  all_goals try simp_all
  all_goals try (cases h; rfl)
  rw [h]
  split <;> rfl
end Patchelf.Research.Soname
