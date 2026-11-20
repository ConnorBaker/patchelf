import PlanName
import RoleOutcome
open Patchelf.Elf ClassView MappedPathSet Patchelf.Research
namespace VersionSupport.PlanName

private theorem simpleRefs (path : pathTag tag = true)
    (valid : ∀ r ∈ pre ++ post, Well pool r) (seen : pathRoleStrings pool (rows pre post tag i) = .ok out) :
    out = ((pre.filterMap (ref pool)) ++ [(tag,(StringTable.mk pool).lookup i)] ++ post.filterMap (ref pool)).toArray := by
  have all : ∀ r ∈ rows pre post tag i, Well pool r := by
    intro r hr
    have : r ∈ pre ∨ r=(tag,i) ∨ r∈post := by simpa [rows,or_assoc] using hr
    rcases this with h|rfl|h
    · exact valid r (List.mem_append_left _ h)
    · exact pathWell path
    · exact valid r (List.mem_append_right _ h)
  rw [refs all] at seen
  simpa [rows,ref,isString path] using (Except.ok.inj seen).symm

private theorem unchangedRefs {rs : List (Nat × Nat)} (hs : ∀ r ∈ rs, pathStringTag r.1 = true →
    (StringTable.mk a).lookup r.2 = (StringTable.mk b).lookup r.2) :
    rs.filterMap (ref a) = rs.filterMap (ref b) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have eq : ref a r = ref b r := by
      by_cases h : pathStringTag r.1 = true
      · simp [ref,h,hs r (by simp) h]
      · simp [ref,h]
    simp [List.filterMap_cons,eq,ih (fun t ht => hs t (by simp [ht]))]

private theorem policies_eq {a b : PathStrings} (same : a.map Prod.fst = b.map Prod.fst) :
    RoleOutcome.policy rs a = RoleOutcome.policy rs b := by
  unfold RoleOutcome.policy
  congr 1
  funext r
  have eq : (a.map Prod.fst).any (fun t => t == r.1) = (b.map Prod.fst).any (fun t => t == r.1) := by rw [same]
  simp only [Array.any_map] at eq
  simp only [Function.comp_def] at eq
  rcases r with ⟨tag,val⟩
  dsimp only at eq ⊢
  rw [eq]

theorem fittingRole (force : Bool) (text : ByteArray) (ordinary : text.isEmpty = false)
    (tag : (if force then 15 else 29) = path) (code : (StringTable.mk b).lookup i = some text)
    (valid : ∀ r ∈ pre ++ post, Well a r ∧ Well b r ∧ pathTag r.1 = false)
    (slots : ∀ r ∈ pre ++ post, pathStringTag r.1 = true → (StringTable.mk a).lookup r.2 = (StringTable.mk b).lookup r.2)
    (before : pathRoleStrings a (rows pre post path i) = .ok u)
    (after : pathRoleStrings b (rows pre post path i) = .ok v) :
    RoleOutcome.left text force (rows pre post path i) u = RoleOutcome.right (rows pre post path i) v := by
  have selected : pathTag path = true := by cases force <;> subst path <;> rfl
  have lhs := simpleRefs selected (fun r h => (valid r h).1) before
  have rhs := simpleRefs selected (fun r h => (valid r h).2.1) after
  have preEq := unchangedRefs (rs := pre) (fun r h => slots r (List.mem_append_left _ h))
  have postEq := unchangedRefs (rs := post) (fun r h => slots r (List.mem_append_right _ h))
  have equal : u.map Prod.fst = v.map Prod.fst := by rw [lhs,rhs,preEq,postEq]; simp
  apply Prod.ext
  · have absent (xs : List (Nat × Option ByteArray)) (ok : ∀ r ∈ xs, pathTag r.1 = false) :
        xs.filter (fun r => pathTag r.1) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simp [ok r hr])
    have p := part (pool := b) (xs := pre) (fun r h => (valid r (List.mem_append_left _ h)).2.2)
    have q := part (pool := b) (xs := post) (fun r h => (valid r (List.mem_append_right _ h)).2.2)
    change _ ++ _ = _ ++ _
    rw [lhs,rhs,preEq,postEq,code]
    apply Array.toList_inj.mp
    simp [paths,ordinary,selected,tag,absent _ p,absent _ q]
  · exact policies_eq equal
end VersionSupport.PlanName
#print axioms VersionSupport.PlanName.fittingRole
