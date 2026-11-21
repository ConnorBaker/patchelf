import Patchelf.Elf.PathRoleRequest
namespace Patchelf.Elf.ClassView

theorem request_after_pathOnly (old : PathRoleValue ByteArray)
    (req : Option (Nat × ByteArray)) (names : List (ByteArray × ByteArray)) :
    (old.request req []).request req names = old.request req names := by
  cases req with
  | none => simp [PathRoleValue.request]
  | some req =>
    rcases req with ⟨tag,text⟩
    cases ht : text.isEmpty <;> cases hp : old.paths.isEmpty <;>
      simp [PathRoleValue.request,PathRoleValue.setPath,ht,hp]

theorem RoleRequest.set_then_rename
    (first : RoleRequest src middle req [] enrolled)
    (second : RoleRequest middle dst req names enrolled) :
    RoleRequest src dst req names enrolled := by
  obtain ⟨a,b,ha,hb,hfirst⟩ := first
  obtain ⟨b',c,hb',hc,hsecond⟩ := second
  have same : b = b' := Except.ok.inj (hb.symm.trans hb')
  subst b'
  refine ⟨a,c,ha,hc,hsecond.trans ?_⟩
  calc
    b.map (PathRoleValue.request req names ∘ observePathRole) =
        (b.map observePathRole).map (PathRoleValue.request req names) := by simp [List.map_map]
    _ = (a.map (PathRoleValue.request req [] ∘ observePathRole)).map
        (PathRoleValue.request req names) := by rw [hfirst]
    _ = a.map (PathRoleValue.request req names ∘ observePathRole) := by
      simp [List.map_map,Function.comp_def,request_after_pathOnly]

#print axioms request_after_pathOnly
#print axioms RoleRequest.set_then_rename
end Patchelf.Elf.ClassView
