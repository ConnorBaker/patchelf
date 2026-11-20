import CacheModePair
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases MappedPathSet Patchelf.Research
namespace CacheRoles
set_option linter.unusedSimpArgs false

def orderedRole (f : PathNameRole → α) (worlds : NameWalk.Worlds) :=
  worlds.map fun (p,rs) => (p,rs.map f)

def needs (rows : Array (Nat × Nat)) := rows.filter fun r => r.1 == 0x6ffffffe

theorem bind_ok {x : Except ε α} {f : α → Except ε β} {z : β} (h : (x >>= f) = .ok z) :
    ∃ a, x = .ok a ∧ f a = .ok z := by cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem eraseSelectors (h : crossSource a = .ok p) :
    orderedRole (fun r => needs r.rows) p.before.worlds = orderedRole (fun r => needs r.rows) p.after.worlds := by
  unfold crossSource at h
  iterate 11 obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨roles,_,h⟩ := bind_ok h
  cases h
  apply map_of_map_eq worldMeaning _ _ roles.same
  intro ⟨p,xs⟩ ⟨q,ys⟩ equal
  obtain ⟨rfl,equal⟩ := Prod.mk.inj equal
  exact Prod.ext rfl (map_of_map_eq roleMeaning _ (fun a b h => congrArg needs (role_fields h).1) equal)

theorem retagNeeds (force : Bool) (xs : Array (Nat × Nat)) :
    needs (xs.map (SearchRole.retag force)) = needs xs := by
  obtain ⟨xs⟩ := xs
  change ((xs.toArray.map _).filter _) = (xs.toArray.filter _)
  simp only [List.map_toArray,List.filter_toArray,List.toArray_inj]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨t,n⟩ := a
    by_cases path : pathTag t
    · have no : (t == 0x6ffffffe) = false := by
        rw [beq_eq_false_iff_ne]; intro ht; subst t; contradiction
      cases force <;> simp [SearchRole.retag,path,SearchRole.modeTag,no,ih,List.filter_cons]
    · have tails := congrArg Array.toList ih
      simp only [List.toList_toArray] at tails
      simp [SearchRole.retag,path,tails,List.filter_cons]
end CacheRoles
